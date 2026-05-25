import os
import json
import argparse
import subprocess
from pathlib import Path

# Base directories relative to the mathlib4 root directory
MATHLIB_SRC_DIR = Path("Mathlib")
EXTRACTED_BASE_DIR = Path("Mathlib_Extracted")
PREPROCESSED_BASE_DIR = Path("Mathlib_Preprocessed")
TEMP_LEAN_FILE = Path("dynamic_preprocessor.lean")

# Ensure environment directories exist
PREPROCESSED_BASE_DIR.mkdir(parents=True, exist_ok=True)
TEMP_LEAN_FILE.parent.mkdir(parents=True, exist_ok=True)

def generate_preprocessing_script(module_name, target_theorems, output_json_path):
    """
    Generates a transient Lean file that loads a specific module, pulls the proof expressions
    for the specified theorems, and runs our preprocessing normalization routines on them.
    """
    
    # Helper to construct a proper nested hierarchical Lean Name from a dot-separated string
    # e.g., "Mathlib.Algebra.Quaternion.coe_re" -> (((anonymous.mkStr "Mathlib").mkStr "Algebra").mkStr "Quaternion").mkStr "coe_re"
    def to_lean_name_construction(full_name):
        parts = full_name.split(".")
        expr = "Lean.Name.anonymous"
        for part in parts:
            expr = f'(Lean.Name.mkStr {expr} "{part}")'
        return expr

    names_list_str = ", ".join([to_lean_name_construction(name) for name in target_theorems])

    lean_code = f"""import {module_name}
import Lean

open Lean Meta

-- Placeholder: Unfold high-level automation lemmas (e.g. simp loops)
def unfoldAutomationLemmas (e : Expr) : MetaM Expr := do
  return e

-- Placeholder: Unfold automatically generated matcher equations
def unfoldGeneratedLemmas (e : Expr) : MetaM Expr := do
  return e

-- Placeholder: Standardize congruence operators using Eq.mpr
def unfoldCongruence (e : Expr) : MetaM Expr := do
  return e

/--
The Master Preprocess Function as specified in Nazrin (Listing 1)
-/
def preprocess (proofExpr : Expr) : MetaM Expr := do
  let e1 ← unfoldAutomationLemmas proofExpr
  let e2 ← unfoldGeneratedLemmas e1
  let e3 ← unfoldCongruence e2
  return e3

def escapeJsonString (s : String) : String :=
  let s := s.replace "\\\\" "\\\\\\\\"
  let s := s.replace "\\"" "\\\\\\""
  let s := s.replace "\\n" "\\\\n"
  s

def runPreprocessingForModule (thmNames : List Name) (outputPath : String) : MetaM Unit := do
  let env ← getEnv
  let mut jsonObjects : List String := []
  
  for name in thmNames do
    match env.find? name with
    | some (ConstantInfo.thmInfo info) => do
        let rawProof := info.value
        let preprocessedProof ← preprocess rawProof
        
        let ppRaw ← PrettyPrinter.ppExpr rawProof
        let ppPreprocessed ← PrettyPrinter.ppExpr preprocessedProof
        
        let escapedRaw := escapeJsonString ppRaw.pretty
        let escapedPreprocessed := escapeJsonString ppPreprocessed.pretty
        
        let jsonItem := "{{\\"name\\": \\"" ++ name.toString ++ "\\", " ++
          "\\"raw_proof\\": \\"" ++ escapedRaw ++ "\\", " ++
          "\\"preprocessed_proof\\": \\"" ++ escapedPreprocessed ++ "\\"}}"
        jsonObjects := jsonItem :: jsonObjects
    | _ => continue

  let finalJsonArray := "[" ++ String.intercalate ",\\n" jsonObjects.reverse ++ "]"
  IO.FS.writeFile outputPath finalJsonArray
  IO.println "SUCCESS"

#eval! runPreprocessingForModule [{names_list_str}] "{output_json_path.as_posix()}"
"""

    with open(TEMP_LEAN_FILE, "w", encoding="utf-8") as f:
        f.write(lean_code)

def main():
    parser = argparse.ArgumentParser(description="Incremental Preprocessing Pipeline (Phase 1).")
    parser.add_argument("--file", type=str, required=True, help="Path to the extracted JSON file.")
    args = parser.parse_args()

    input_json_path = Path(args.file).resolve()
    if not input_json_path.exists():
        print(f"Error: Target file {input_json_path} does not exist.")
        return

    print(f"Found 1 extracted file to process.")
    print(f"Processing: {input_json_path.name} ... ", end="", flush=True)

    # 1. Read extracted file to extract theorem names
    with open(input_json_path, "r", encoding="utf-8") as f:
        try:
            data = json.load(f)
        except json.JSONDecodeError:
            print("Failed (Malformed input JSON)")
            return

    if not data:
        print("Skipped (Empty dataset)")
        return

    # 2. Reconstruct the Lean Module Name from the path structure
    parts = input_json_path.with_suffix("").parts
    if "Mathlib_Extracted" in parts:
        idx = parts.index("Mathlib_Extracted")
        module_relative_parts = parts[idx+1:]
    else:
        module_relative_parts = parts[-2:] 
        
    module_name = "Mathlib." + ".".join(module_relative_parts)
    theorem_names = [item["name"] for item in data if "name" in item]

    # 3. Determine target output path inside Mathlib_Preprocessed
    relative_output_path = Path(*module_relative_parts).with_suffix(".json")
    output_json_path = PREPROCESSED_BASE_DIR / relative_output_path
    output_json_path.parent.mkdir(parents=True, exist_ok=True)

    # 4. Build transient code and execute inside environment
    generate_preprocessing_script(module_name, theorem_names, output_json_path)

    try:
        result = subprocess.run(
            ["lake", "env", "lean", str(TEMP_LEAN_FILE)],
            capture_output=True,
            text=True,
            check=True,
            encoding="utf-8"
        )
        
        if "SUCCESS" in result.stdout:
            print(f"Infrastructure Verified! Saved to {output_json_path}")
        else:
            print("Execution issue during loading.")
            if result.stderr:
                print(f"\nLean Compiler Stderr:\n{result.stderr}")
    except subprocess.CalledProcessError as e:
        print(f"Compiler Error setup! Skipping.")
        print(f"Error output:\n{e.stderr if e.stderr else e.stdout}")

    if TEMP_LEAN_FILE.exists():
        os.remove(TEMP_LEAN_FILE)

if __name__ == "__main__":
    main()