import json
import argparse
import re
from pathlib import Path

# Absolute paths to avoid resolution mismatch errors
PREPROCESSED_BASE_DIR = Path("Mathlib_Preprocessed").resolve()
ATOMIZED_BASE_DIR = Path("Mathlib_Atomized").resolve()
ATOMIZED_BASE_DIR.mkdir(parents=True, exist_ok=True)

class TransposingAtomizerEngine:
    def __init__(self):
        # Known equivalence/core lemmas that map to specialized primitive tactics
        self.equivalence_lemmas = {
            "Eq.trans": "trans",
            "Eq.symm": "symm",
            "Eq.refl": "refl",
            "congrArg": "congr",
            "congrFun": "congr",
            "congr": "congr"
        }

    def unroll_application(self, node):
        """
        Flattens nested Expr.app nodes into a head node and a linear list of arguments.
        Lean represents f(x, y) as (app (app f x) y).
        """
        args = []
        current = node
        while current.get("kind") == "app":
            args.append(current.get("arg"))
            current = current.get("fn")
        # Since we accumulated arguments from outside-in, reverse them to get left-to-right order
        args.reverse()
        return current, args

    def extract_free_variables(self, type_str):
        """
        Helper to find referenced local hypotheses or variable names inside a goal type string
        to determine cross-section dependencies.
        """
        if not type_str:
            return set()
        # Find alphanumeric identifiers that represent variables in the type string
        return set(re.findall(r'\b[a-zA-Z_][a-zA-Z0-9_]*\b', type_str))

    def compute_dependency_score(self, goal_a, goal_b):
        """
        Calculates if goal_b is a predecessor dependency of goal_a.
        Returns higher score if terms/types from goal_b are nested or required inside goal_a.
        """
        type_a = goal_a[0]
        type_b = goal_b[0]
        
        vars_a = self.extract_free_variables(type_a)
        vars_b = self.extract_free_variables(type_b)
        
        # If goal_b's type string appears inside goal_a's type, or they share structural dependencies
        if type_b in type_a:
            return 1
        # Check cross-section variable intersections
        if vars_b.intersection(vars_a):
            return 1
        return 0

    def sort_goals_by_dependency(self, goal_queue):
        """
        Section 4.2: Topological Transposition Pass.
        Sorts active sub-goals by pushing prerequisite dependencies to the front.
        """
        if len(goal_queue) <= 1:
            return goal_queue
            
        # Basic topological sort using insertion-based priority shifting
        sorted_queue = []
        for current_goal in goal_queue:
            inserted = False
            for i, existing_goal in enumerate(sorted_queue):
                # If current_goal is a dependency prerequisite for the existing_goal, insert before it
                if self.compute_dependency_score(existing_goal, current_goal) > 0:
                    sorted_queue.insert(i, current_goal)
                    inserted = True
                    break
            if not inserted:
                sorted_queue.append(current_goal)
        return sorted_queue

    def atomize_proof(self, initial_goal_type, proof_expr_ast):
        trace = []
        # (current_goal_type, current_proof_node)
        goal_queue = [(initial_goal_type, proof_expr_ast)]

        while goal_queue:
            current_goal_type, current_node = goal_queue.pop(0)
            if not current_node:
                continue

            kind = current_node.get("kind")
            node_type = current_node.get("type")

            # 1. Binders -> intro
            if kind in ["lam", "forall"]:
                var_name = current_node.get("var_name", "x")
                body = current_node.get("body", {})
                trace.append({
                    "atomic_tactic": "intro",
                    "argument": var_name,
                    "goal_before": current_goal_type,
                    "goal_after": body.get("type", "Unknown")
                })
                goal_queue.append((body.get("type"), body))

            # 2. Leaf Application / Final Values -> exact / rfl
            elif kind in ["const", "fvar"]:
                name = current_node.get("name") if kind == "const" else current_node.get("id")
                
                if name == "Eq.refl":
                    trace.append({
                        "atomic_tactic": "rfl",
                        "argument": None,
                        "goal_before": current_goal_type,
                        "goal_after": "Solved"
                    })
                else:
                    trace.append({
                        "atomic_tactic": "exact",
                        "argument": name,
                        "goal_before": current_goal_type,
                        "goal_after": "Solved"
                    })

            # 3. Functional Applications -> Deconstruct into apply, tailArg, cases, or congr
            elif kind == "app":
                head_node, arguments = self.unroll_application(current_node)
                head_kind = head_node.get("kind")
                head_name = head_node.get("name") if head_kind == "const" else head_node.get("id")

                # Subcase A: Check for Inductive Eliminators (.casesOn, .rec, .recOn) -> cases
                if head_kind == "const" and any(head_name.endswith(sfx) for sfx in [".casesOn", ".rec", ".recOn"]):
                    trace.append({
                        "atomic_tactic": "cases",
                        "argument": head_name,
                        "goal_before": current_goal_type,
                        "goal_after": "Inductive split"
                    })
                    
                # Subcase B: Check for Equivalence Operators -> congr
                elif head_kind == "const" and head_name in ["congrArg", "congrFun", "Eq.mpr"]:
                    trace.append({
                        "atomic_tactic": "congr",
                        "argument": head_name,
                        "goal_before": current_goal_type,
                        "goal_after": "Equivalence transport"
                    })
                    
                # Subcase C: Standard Lemma application -> apply + tailArg chain
                else:
                    trace.append({
                        "atomic_tactic": "apply",
                        "argument": head_name,
                        "goal_before": current_goal_type,
                        "goal_after": "Frame applied"
                    })
                    
                    # Subsequent parameters are emitted as structural tail arguments
                    if len(arguments) > 1:
                        for idx, arg in enumerate(arguments[1:]):
                            trace.append({
                                "atomic_tactic": "tailArg",
                                "argument": f"arg_{idx}",
                                "goal_before": current_goal_type,
                                "goal_after": "Chain extended"
                            })

                # Queue up all arguments generated by this tree branch
                new_subgoals = []
                for arg in arguments:
                    if arg and arg.get("kind") in ["app", "lam", "forall", "const", "fvar"]:
                        new_subgoals.append((arg.get("type"), arg))
                
                # Apply Section 4.2 Cross-Section Dependency Sorting Pass
                transposed_subgoals = self.sort_goals_by_dependency(new_subgoals)
                goal_queue = transposed_subgoals + goal_queue
                
            else:
                continue

        return trace
        
    def process_theorem(self, theorem_data):
        initial_goal = theorem_data.get("theorem_type_ast", {}).get("type", "Unknown")
        proof_ast = theorem_data.get("proof_expr_ast")
        
        if not proof_ast:
            return None
            
        linear_trace = self.atomize_proof(initial_goal, proof_ast)
        return {
            "theorem_name": theorem_data.get("name"),
            "is_changed": theorem_data.get("is_changed", False),
            "trace": linear_trace
        }

def main():
    parser = argparse.ArgumentParser(description="Transposing Atomization Engine Pass 2")
    parser.add_argument("--file", type=str, required=True, help="Path to preprocessed JSON dataset file.")
    args = parser.parse_args()

    input_path = Path(args.file).resolve()
    if not input_path.exists():
        print(f"Error: Target file {input_path} does not exist.")
        return

    print(f"Loading preprocessed metadata: {input_path.name} ... ", end="", flush=True)
    with open(input_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    print("Done.")

    engine = TransposingAtomizerEngine()
    processed_records = []

    print(f"Linearizing {len(data)} theorem structures into atomic paths...")
    for item in data:
        record = engine.process_theorem(item)
        if record:
            processed_records.append(record)

    relative_path = input_path.relative_to(PREPROCESSED_BASE_DIR)
    output_json_path = ATOMIZED_BASE_DIR / relative_path
    output_json_path.parent.mkdir(parents=True, exist_ok=True)

    with open(output_json_path, "w", encoding="utf-8") as out_f:
        json.dump(processed_records, out_f, indent=2)

    print(f"SUCCESS: Saved {len(processed_records)} training trajectories to {output_json_path}\n")

if __name__ == "__main__":
    main()