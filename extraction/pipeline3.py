import os
import argparse
import subprocess
from pathlib import Path

# Setup root paths relative to where you run this script
MATHLIB_SRC_DIR = Path("Mathlib")
OUTPUT_BASE_DIR = Path("Mathlib_Extracted")
TEMP_LEAN_FILE = Path("dynamic_exporter.lean")

# Ensure temporary execution directory exists
TEMP_LEAN_FILE.parent.mkdir(parents=True, exist_ok=True)

def collect_lean_files(src_dir):
    """Finds all .lean files in the Mathlib directory tree."""
    return list(src_dir.glob("**/*.lean"))

def path_to_module_name(lean_file_path, src_dir):
    """Converts a file path cleanly into a Lean dot-notation module namespace."""
    relative_path = lean_file_path.relative_to(src_dir.parent)
    parts = relative_path.with_suffix("").parts
    return ".".join(parts)

def generate_lean_script(module_name, output_path, export_format):
    """Generates a transient Lean file using your exact verified extraction logic."""
    
    # Using python raw text blocks to preserve exact backslash counts for Lean compilation
    lean_header = f"""import {module_name}
import Lean

open Lean Meta

/--
Convert list of names to JSON string array
-/
def namesToJsonStr (names : List Name) : String :=
  "[" ++
    String.intercalate ", "
      (names.map (fun n => "\\"" ++ n.toString ++ "\\""))
  ++ "]"

/--
Escape JSON-sensitive characters
-/
def escapeJsonString (s : String) : String :=
  let s := s.replace "\\\\" "\\\\\\\\"
  let s := s.replace "\\"" "\\\\\\""
  let s := s.replace "\\n" "\\\\n"
  s

/--
Extract binder structure from proof term
-/
def getBinderMetadata (e : Expr) : List String :=
  let rec loop : Expr → List String → List String
    | Expr.lam name _ body _, acc =>
        loop body (s!"λ:{{name.toString}}" :: acc)

    | Expr.forallE name _ body _, acc =>
        loop body (s!"∀:{{name.toString}}" :: acc)

    | Expr.mdata _ body, acc =>
        loop body acc

    | _, acc =>
        acc.reverse

  loop e []
"""

    json_body = f"""def exportTheoremsExhaustiveJson
    (targetModuleName : Name)
    (outputPath : String)
    : MetaM Unit := do

  let env ← getEnv

  /- Find target module index -/
  let mut targetIdx? : Option ModuleIdx := none

  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == targetModuleName then
      targetIdx? := some i
      break

  match targetIdx? with
  | none =>
      IO.println s!"ERROR: module not found: {{targetModuleName}}"

  | some idx =>

      /- Collect theorem constants from module -/
      let moduleTheorems :=
        env.constants.fold (init := []) fun acc name cinfo =>

          if env.getModuleIdxFor? name == some idx then
            match cinfo with
            | ConstantInfo.thmInfo info =>
                (name, cinfo.type, info.value) :: acc

            | _ =>
                acc
          else
            acc

      let mut jsonObjects : List String := []

      /- Process each theorem -/
      for (name, typeExpr, proofExpr) in moduleTheorems do

        let ppType ← PrettyPrinter.ppExpr typeExpr
        let ppProof ← PrettyPrinter.ppExpr proofExpr

        let typeDeps :=
          typeExpr.getUsedConstants.toList

        let proofDeps :=
          proofExpr.getUsedConstants.toList

        let allDeps :=
          (typeDeps ++ proofDeps).eraseDups

        let arity :=
          typeExpr.getForallArity

        let binderTreeData :=
          "[" ++
            String.intercalate ", "
              ((getBinderMetadata proofExpr).map
                (fun b => "\\"" ++ b ++ "\\""))
          ++ "]"

        let escapedType :=
          escapeJsonString ppType.pretty

        let escapedProof :=
          escapeJsonString ppProof.pretty

        let depsJson :=
          namesToJsonStr allDeps

        let jsonItem :=
          "{{"
          ++ "\\"name\\": \\"" ++ name.toString ++ "\\", "
          ++ "\\"arity\\": " ++ toString arity ++ ", "
          ++ "\\"statement\\": \\"" ++ escapedType ++ "\\", "
          ++ "\\"proof\\": \\"" ++ escapedProof ++ "\\", "
          ++ "\\"structural_flags\\": {{"
          ++ "\\"is_lambda\\": "
          ++ (if proofExpr.isLambda then "true" else "false")
          ++ ", "
          ++ "\\"is_app\\": "
          ++ (if proofExpr.isApp then "true" else "false")
          ++ "}}, "
          ++ "\\"binders\\": " ++ binderTreeData ++ ", "
          ++ "\\"dependencies\\": " ++ depsJson
          ++ "}}"

        jsonObjects := jsonItem :: jsonObjects

      let finalJsonArray :=
        "["
        ++ String.intercalate ",\\n" jsonObjects.reverse
        ++ "]"

      IO.FS.writeFile outputPath finalJsonArray

      IO.println s!"SUCCESS: {{moduleTheorems.length}} theorems extracted."

#eval! exportTheoremsExhaustiveJson `{module_name} "{output_path.as_posix()}"
"""

    txt_body = f"""def exportTheoremsExhaustiveTxt
    (targetModuleName : Name)
    (outputPath : String)
    : MetaM Unit := do

  let env ← getEnv
  let mut targetIdx? : Option ModuleIdx := none

  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == targetModuleName then
      targetIdx? := some i
      break

  match targetIdx? with
  | none => IO.println s!"ERROR: module not found: {{targetModuleName}}"
  | some idx =>
      let moduleTheorems :=
        env.constants.fold (init := []) fun acc name cinfo =>
          if env.getModuleIdxFor? name == some idx then
            match cinfo with
            | ConstantInfo.thmInfo info => (name, cinfo.type, info.value) :: acc
            | _ => acc
          else acc

      let mut fileContent := ""
      for (name, typeExpr, proofExpr) in moduleTheorems.reverse do
        let ppType ← PrettyPrinter.ppExpr typeExpr
        let ppProof ← PrettyPrinter.ppExpr proofExpr

        let typeDeps := typeExpr.getUsedConstants.toList
        let proofDeps := proofExpr.getUsedConstants.toList
        let allDeps := (typeDeps ++ proofDeps).eraseDups
        let arity := typeExpr.getForallArity
        let bindersList := getBinderMetadata proofExpr

        fileContent := fileContent ++ s!"THEOREM NAME     : {{name}}\\n"
        fileContent := fileContent ++ s!"ARITY            : {{arity}}\\n"
        fileContent := fileContent ++ s!"STATEMENT        : {{ppType.pretty}}\\n"
        fileContent := fileContent ++ s!"STRUCTURAL FLAGS : is_lambda={{proofExpr.isLambda}}, is_app={{proofExpr.isApp}}\\n"
        fileContent := fileContent ++ s!"BINDER SEQUENCE  : {{bindersList}}\\n"
        fileContent := fileContent ++ s!"DEPENDENCIES     : {{allDeps.map Name.toString}}\\n"
        fileContent := fileContent ++ s!"PROOF VALUE      :\\n{{ppProof.pretty}}\\n"
        fileContent := fileContent ++ s!"---------------------------------------------------------\\n\\n"

      IO.FS.writeFile outputPath fileContent
      IO.println s!"SUCCESS: {{moduleTheorems.length}} theorems extracted."

#eval! exportTheoremsExhaustiveTxt `{module_name} "{output_path.as_posix()}"
"""

    full_code = lean_header + (json_body if export_format == "json" else txt_body)
    
    with open(TEMP_LEAN_FILE, "w", encoding="utf-8") as f:
        f.write(full_code)

def main():
    parser = argparse.ArgumentParser(description="Batch extract Mathlib theorems.")
    parser.add_argument(
        "--format", 
        type=str, 
        default="json", 
        choices=["json", "txt"],
        help="Output structure (choices: json, txt)"
    )
    parser.add_argument(
        "--file", 
        type=str, 
        default=None, 
        help="Path to a specific Lean file to extract (optional)"
    )
    args = parser.parse_args()

    if args.file:
        lean_file = Path(args.file)
        if not lean_file.exists():
            print(f"Error: {lean_file} not found.")
            return
        lean_files = [lean_file]
    else:
        print(f"Scanning Mathlib directory...")
        lean_files = collect_lean_files(MATHLIB_SRC_DIR)
        
    total_files = len(lean_files)

    for idx, lean_file in enumerate(lean_files, 1):
        module_name = path_to_module_name(lean_file, MATHLIB_SRC_DIR)
        
        target_extension = f".{args.format}"
        output_path = OUTPUT_BASE_DIR / lean_file.relative_to(MATHLIB_SRC_DIR).with_suffix(target_extension)
        output_path.parent.mkdir(parents=True, exist_ok=True)

        print(f"[{idx}/{total_files}] Processing: {module_name} ... ", end="", flush=True)

        if output_path.exists() and output_path.stat().st_size > 0:
            print("Skipped (Already exists)")
            continue

        generate_lean_script(module_name, output_path, args.format)

        try:
            result = subprocess.run(
                ["lake", "env", "lean", str(TEMP_LEAN_FILE)],
                capture_output=True,
                text=True,
                check=True,
                encoding="utf-8"
            )
            
            if "SUCCESS" in result.stdout:
                print("Done!")
            else:
                print("Failed.")
        except subprocess.CalledProcessError:
            print(f"Compiler Error! Skipping file.")
            continue

    if TEMP_LEAN_FILE.exists():
        os.remove(TEMP_LEAN_FILE)

if __name__ == "__main__":
    main()