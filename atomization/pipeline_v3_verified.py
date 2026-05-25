#!/usr/bin/env python3
"""
Nazrin Pipeline Phase 2: Transposing Atomization with Automated Batch Kernel Verification.
Deconstructs compiled Lean 4 core expressions into canonical atomic tactic sequences
and verifies their mathematical validity by invoking the native Lean 4 compiler.
"""

import json
import argparse
import subprocess
import tempfile
import re
import sys
import time
import os
from pathlib import Path

# Absolute path configurations to eliminate cross-platform environment mismatches
MOD_ROOT = Path(".").resolve()
PREPROCESSED_BASE_DIR = MOD_ROOT / "Mathlib_Preprocessed"
ATOMIZED_BASE_DIR = MOD_ROOT / "Mathlib_Atomized"
ATOMIZED_BASE_DIR.mkdir(parents=True, exist_ok=True)

class VerifiedAtomizerPipeline:
    def __init__(self, project_root: Path):
        self.project_root = project_root
        # Mapping rules for core equivalence operators
        self.equivalence_ops = {
            "Eq.trans": "trans",
            "Eq.symm": "symm",
            "Eq.refl": "rfl",
            "congrArg": "congruenceArg",
            "congrFun": "congruenceFun"
        }

    def unroll_application(self, node: dict) -> tuple:
        """
        Flattens left-associated nested Expr.app structures back into 
        the underlying head constant/variable and its linear arguments list.
        """
        args = []
        current = node
        while current.get("kind") == "app":
            args.append(current.get("arg"))
            current = current.get("fn")
        args.reverse()
        return current, args

    def extract_identifiers(self, type_str: str) -> set:
        """Extracts individual variable identifiers from type signatures to map cross-dependencies."""
        if not type_str:
            return set()
        # Find alphanumeric identifiers, excluding common Lean keywords or symbols
        return set(re.findall(r'\b[a-zA-Z_][a-zA-Z0-9_]*\b', type_str))

    def sort_goals_by_dependency(self, goal_queue: list) -> list:
        """
        Section 4.2: Topological Transposition Pass.
        Re-orders spawned subgoals to ensure variable dependencies are processed upstream.
        """
        if len(goal_queue) <= 1:
            return goal_queue
            
        sorted_queue = []
        for current_goal in goal_queue:
            inserted = False
            type_curr = current_goal[0] or ""
            vars_curr = self.extract_identifiers(type_curr)
            
            for i, existing_goal in enumerate(sorted_queue):
                type_ex = existing_goal[0] or ""
                vars_ex = self.extract_identifiers(type_ex)
                
                # If current goal provides an identity signature required by the existing goal
                # (Heuristic: current goal's type or variables appear in existing goal)
                if type_curr in type_ex or vars_curr.intersection(vars_ex):
                    sorted_queue.insert(i, current_goal)
                    inserted = True
                    break
            if not inserted:
                sorted_queue.append(current_goal)
        return sorted_queue

    def decompile_proof(self, initial_goal: str, root_node: dict) -> tuple:
        """
        Processes an expression tree, synthesizing both the training-facing
        atomic trace schema and the verification-facing interactive script.
        """
        nazrin_trace = []
        lean_tactics = []
        # Queue of tuples: (goal_type_string, expr_node)
        goal_queue = [(initial_goal, root_node)]

        while goal_queue:
            current_goal, current_node = goal_queue.pop(0)
            if not current_node:
                continue

            kind = current_node.get("kind")
            
            if kind == "lam":
                var_name = current_node.get("var_name", "x")
                body = current_node.get("body", {})
                nazrin_trace.append({
                    "atomic_tactic": "intro",
                    "argument": var_name,
                    "goal_before": current_goal
                })
                lean_tactics.append(f"intro {var_name}")
                goal_queue.insert(0, (body.get("type"), body))

            elif kind == "forall":
                var_name = current_node.get("var_name", "x")
                body = current_node.get("body", {})
                nazrin_trace.append({
                    "atomic_tactic": "pi",
                    "argument": var_name,
                    "goal_before": current_goal
                })
                # In Lean tactics, 'pi' isn't standard, we use 'intro' or similar 
                # but for 'pi' specifically we might need a custom mapping or just 'intro'
                lean_tactics.append(f"intro {var_name}") 
                goal_queue.insert(0, (body.get("type"), body))

            elif kind in ["const", "fvar"]:
                name = current_node.get("name") if kind == "const" else current_node.get("id")
                if name == "Eq.refl":
                    nazrin_trace.append({"atomic_tactic": "rfl", "argument": None, "goal_before": current_goal})
                    lean_tactics.append("rfl")
                else:
                    nazrin_trace.append({"atomic_tactic": "exact", "argument": name, "goal_before": current_goal})
                    lean_tactics.append(f"exact {name}")

            elif kind == "app":
                head, arguments = self.unroll_application(current_node)
                head_kind = head.get("kind")
                head_name = head.get("name") if head_kind == "const" else head.get("id")

                # Section 4.1 Check: Inductive Eliminators (.rec, .casesOn, .recOn)
                if head_kind == "const" and any(str(head_name).endswith(sfx) for sfx in [".casesOn", ".rec", ".recOn"]):
                    # Identify the target hypothesis variable being unpacked (usually first arg)
                    target_var = arguments[0].get("id", "h") if arguments and arguments[0].get("kind") == "fvar" else "h"
                    nazrin_trace.append({"atomic_tactic": "cases", "argument": head_name, "goal_before": current_goal})
                    lean_tactics.append(f"cases {target_var}")
                    
                # Section 4.1 Check: Special operations
                elif head_kind == "const" and head_name == "Eq.mp":
                    nazrin_trace.append({"atomic_tactic": "motivatedApply", "argument": head_name, "goal_before": current_goal})
                    # Eq.mp is like apply Eq.mp or just handling transport
                    lean_tactics.append(f"apply Eq.mp")
                elif head_kind == "const" and head_name == "Eq.mpr":
                    nazrin_trace.append({"atomic_tactic": "motivatedApply", "argument": head_name, "goal_before": current_goal})
                    lean_tactics.append(f"apply Eq.mpr")
                elif head_kind == "const" and head_name in self.equivalence_ops:
                    op = self.equivalence_ops[head_name]
                    nazrin_trace.append({"atomic_tactic": op, "argument": head_name, "goal_before": current_goal})
                    lean_tactics.append(op if op != "rfl" else "rfl")
                else:
                    # Standard functional application
                    nazrin_trace.append({"atomic_tactic": "apply", "argument": head_name, "goal_before": current_goal})
                    lean_tactics.append(f"apply {head_name if head_name else '(_)'}")
                    
                    if len(arguments) > 1:
                        for idx, _ in enumerate(arguments[1:]):
                            nazrin_trace.append({
                                "atomic_tactic": "tailArg",
                                "argument": f"arg_{idx}",
                                "goal_before": current_goal
                            })

                # Compute dependency sorting on arguments to update execution order
                new_subgoals = []
                for arg in arguments:
                    # Only treat as a subgoal if it's not a simple leaf that we would 'exact' immediately
                    # In atomic tactics, every argument is a step.
                    new_subgoals.append((arg.get("type"), arg))
                        
                transposed = self.sort_goals_by_dependency(new_subgoals)
                goal_queue = transposed + goal_queue
                
            elif kind in ["sort", "lit"]:
                nazrin_trace.append({"atomic_tactic": "inhabit", "argument": None, "goal_before": current_goal})
                lean_tactics.append("inferInstance")
            else:
                continue

        return nazrin_trace, lean_tactics

    def verify_with_lean_kernel(self, module: str, theorem_name: str, theorem_type: str, tactics: list) -> tuple:
        """
        Dynamically provisions a temporary Lean file, executes the Lean 4 compiler frontend,
        and captures structural diagnostic errors to confirm kernel verification status.
        """
        if not tactics:
            return False, "No atomic tactics generated."
            
        tactic_block = "\n  ".join(tactics)
        
        # Determine import module name
        import_mod = module.replace("\\", ".").replace("/", ".").replace(".json", "")
        if "Mathlib_Preprocessed" in import_mod:
            import_mod = import_mod.split("Mathlib_Preprocessed.")[-1]
            if not import_mod.startswith("Mathlib"):
                import_mod = "Mathlib." + import_mod

        lean_code = f"""import {import_mod}

open Lean Meta

-- Automated Nazrin Trajectory Verification Block
theorem verify_{theorem_name.replace('.', '_')} : {theorem_type} := by
  {tactic_block}
"""
        
        with tempfile.NamedTemporaryFile(suffix=".lean", dir=self.project_root, mode="w", delete=False, encoding="utf-8") as tmp:
            tmp.write(lean_code)
            tmp_path = Path(tmp.name)

        try:
            # Run via lake env to bind paths, mathematical dependencies, and binaries
            res = subprocess.run(
                ["lake", "env", "lean", str(tmp_path)],
                capture_output=True, text=True, cwd=self.project_root, timeout=60,
                encoding="utf-8"
            )
            
            is_valid = (res.returncode == 0) and ("error:" not in res.stderr) and ("error:" not in res.stdout)
            err_msg = res.stderr if res.stderr else res.stdout
            return is_valid, err_msg.strip()
            
        except subprocess.TimeoutExpired:
            return False, "Lean compiler verification pass timed out (60s limits exceeded)."
        except Exception as e:
            return False, f"Subprocess exception: {str(e)}"
        finally:
            if tmp_path.exists():
                tmp_path.unlink()

def main():
    parser = argparse.ArgumentParser(description="Verified Transposing Atomizer Engine Pipeline")
    parser.add_argument("--file", type=str, required=True, help="Target preprocessed JSON metadata file path.")
    args = parser.parse_args()

    input_path = Path(args.file).resolve()
    if not input_path.exists():
        print(f"\033[91mError: Target preprocessed data file {input_path} not found.\033[0m")
        sys.exit(1)

    print(f"\033[94mInitializing Environment Verification Pipeline for: {input_path.name}\033[0m")
    with open(input_path, "r", encoding="utf-8") as f:
        data = json.load(f)

    pipeline = VerifiedAtomizerPipeline(project_root=MOD_ROOT)
    output_records = []
    lean_file_blocks = []
    
    verified_count = 0
    failed_count = 0
    start_time = time.time()

    # Determine output path structure
    try:
        relative_module_path = input_path.relative_to(PREPROCESSED_BASE_DIR)
    except ValueError:
        relative_module_path = Path(input_path.name)

    print(f"Processing and verifying {len(data)} individual mathematical theorems...")
    for idx, item in enumerate(data):
        name = item.get("name", f"unknown_thm_{idx}")
        thm_type_node = item.get("theorem_type_ast", {})
        thm_type_str = thm_type_node.get("type", "")
        proof_ast = item.get("proof_expr_ast")

        if not proof_ast or not thm_type_str:
            continue

        # Step 1: Decompile tree into dual traces
        nazrin_trace, lean_tactics = pipeline.decompile_proof(thm_type_str, proof_ast)
        
        # Step 2: Pass interactive track straight into the native Lean 4 Compiler
        is_verified, diagnostic = pipeline.verify_with_lean_kernel(str(relative_module_path), name, thm_type_str, lean_tactics)

        if is_verified:
            verified_count += 1
            status_marker = "\033[92m[VERIFIED]\033[0m"
        else:
            failed_count += 1
            status_marker = "\033[91m[REJECTED]\033[0m"

        output_records.append({
            "theorem_name": name,
            "theorem_type": thm_type_str,
            "kernel_verified": is_verified,
            "compiler_diagnostics": diagnostic if not is_verified else "None",
            "trace": nazrin_trace
        })

        tactic_block = "\n  ".join(lean_tactics) if lean_tactics else "skip"
        lean_file_blocks.append(
            f"-- Status: {'VERIFIED' if is_verified else 'REJECTED'}\n"
            f"-- Diagnostics: {diagnostic}\n"
            f"theorem verify_{name.replace('.', '_')} : {thm_type_str} := by\n  {tactic_block}\n"
        )

        # Real-time stdout status ticker line
        sys.stdout.write(f"\rProgress: [{idx+1}/{len(data)}] -> {status_marker} {name[:40]}")
        sys.stdout.flush()

    # Save output trajectories to matching subpath in Mathlib_Atomized
    output_json_path = ATOMIZED_BASE_DIR / relative_module_path
    output_json_path.parent.mkdir(parents=True, exist_ok=True)
    
    with open(output_json_path, "w", encoding="utf-8") as out_f:
        json.dump(output_records, out_f, indent=2)

    output_lean_path = output_json_path.with_suffix(".lean")
    import_mod = str(relative_module_path).replace("\\", ".").replace("/", ".").replace(".json", "")
    if "Mathlib_Preprocessed" in import_mod:
        import_mod = import_mod.split("Mathlib_Preprocessed.")[-1]
    if not import_mod.startswith("Mathlib"):
        import_mod = "Mathlib." + import_mod

    consolidated_lean = f"import {import_mod}\n\nopen Lean Meta\n\n" + "\n".join(lean_file_blocks)
    with open(output_lean_path, "w", encoding="utf-8") as out_lean_f:
        out_lean_f.write(consolidated_lean)

    elapsed = time.time() - start_time
    yield_rate = (verified_count / len(data)) * 100 if data else 0
    
    print("\n\n\033[92m================ ATOMIZATION PIPELINE SUMMARY ================\033[0m")
    print(f"Total Processed Theorems      : {len(data)}")
    print(f"Kernel-Verified Trajectories  : {verified_count}")
    print(f"Rejected/Anomalous Pipelines  : {failed_count}")
    print(f"Total Pipeline Execution Time : {elapsed:.2f} seconds")
    print(f"Soundness Pipeline Yield Rate : {yield_rate:.2f}%")
    print(f"Verified dataset saved to     : {output_json_path}")
    print("\033[92m==============================================================\033[0m\n")

if __name__ == "__main__":
    main()
