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
    """Generates a transient Lean file that outputs data based on the chosen format selection."""
    
    # Common helper routines used by Lean
    lean_header = f"""import {module_name}
import Lean

open Lean Meta

def namesToJsonStr (names : List Name) : String :=
  "[" ++ String.intercalate ", " (names.map (fun n => "\\"" ++ n.toString ++ "\\"")) ++ "]"

def escapeJsonString (s : String) : String :=
  let s := s.replace "\\\\" "\\\\\\\\"
  let s := s.replace "\\"" "\\\\\\""
  let s := s.replace "\\n" "\\\\n"
  s
"""

    # Lean code block specifically tailored for JSON serialization logic
    json_body = f"""def exportTheoremsToFullJson (targetModuleName : Name) (outputPath : String) : MetaM Unit := do
  let env ← getEnv
  let mut targetIdx? : Option ModuleIdx := none
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == targetModuleName then
      targetIdx? := some i
      break

  match targetIdx? with
  | none => IO.println s!"ERROR"
  | some idx =>
      let moduleTheorems := env.constants.fold (init := []) fun acc name cinfo =>
        if env.getModuleIdxFor? name == some idx then
          match cinfo with
          | ConstantInfo.thmInfo info => (name, cinfo.type, info.value) :: acc
          | _ => acc
        else acc

      let mut jsonObjects : List String := []
      for (name, typeExpr, proofExpr) in moduleTheorems do
        let ppType ← PrettyPrinter.ppExpr typeExpr
        let ppProof ← PrettyPrinter.ppExpr proofExpr
        
        let typeDeps := typeExpr.getUsedConstants.toList
        let proofDeps := proofExpr.getUsedConstants.toList
        let allDeps := (typeDeps ++ proofDeps).eraseDups
        
        let escapedType := escapeJsonString ppType.pretty
        let escapedProof := escapeJsonString ppProof.pretty
        let depsJson := namesToJsonStr allDeps
        
        let jsonItem := "{{\\"name\\": \\"" ++ name.toString ++ "\\", \\"statement\\": \\"" ++ escapedType ++ "\\", \\"proof\\": \\"" ++ escapedProof ++ "\\", \\"dependencies\\": " ++ depsJson ++ "}}"
        jsonObjects := jsonItem :: jsonObjects

      let finalJsonArray := "[" ++ String.intercalate ",\\n" jsonObjects ++ "]"
      IO.FS.writeFile outputPath finalJsonArray
      IO.println s!"SUCCESS: {{moduleTheorems.length}} theorems extracted."

#eval! exportTheoremsToFullJson `{module_name} "{output_path.as_posix()}"
"""

    # Lean code block tailored for human-readable plain text logs
    txt_body = f"""def exportTheoremsToTxt (targetModuleName : Name) (outputPath : String) : MetaM Unit := do
  let env ← getEnv
  let mut targetIdx? : Option ModuleIdx := none
  for i in [0:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == targetModuleName then
      targetIdx? := some i
      break

  match targetIdx? with
  | none => IO.println s!"ERROR"
  | some idx =>
      let moduleTheorems := env.constants.fold (init := []) fun acc name cinfo =>
        if env.getModuleIdxFor? name == some idx then
          match cinfo with
          | ConstantInfo.thmInfo info => (name, cinfo.type, info.value) :: acc
          | _ => acc
        else acc

      let mut fileContent := ""
      for (name, typeExpr, proofExpr) in moduleTheorems do
        let ppType ← PrettyPrinter.ppExpr typeExpr
        let ppProof ← PrettyPrinter.ppExpr proofExpr
        
        let typeDeps := typeExpr.getUsedConstants.toList
        let proofDeps := proofExpr.getUsedConstants.toList
        let allDeps := (typeDeps ++ proofDeps).eraseDups
        
        fileContent := fileContent ++ s!"THEOREM NAME: {{name}}\\n"
        fileContent := fileContent ++ s!"STATEMENT   : {{ppType.pretty}}\\n"
        fileContent := fileContent ++ s!"PROOF VALUE :\\n{{ppProof.pretty}}\\n"
        fileContent := fileContent ++ s!"DEPENDENCIES: {{allDeps.map Name.toString}}\\n"
        fileContent := fileContent ++ s!"---------------------------------------------------------\\n\\n"

      IO.FS.writeFile outputPath fileContent
      IO.println s!"SUCCESS: {{moduleTheorems.length}} theorems extracted."

#eval! exportTheoremsToTxt `{module_name} "{output_path.as_posix()}"
"""

    # Combine configurations depending on command-line argument selection
    full_code = lean_header + (json_body if export_format == "json" else txt_body)
    
    with open(TEMP_LEAN_FILE, "w", encoding="utf-8") as f:
        f.write(full_code)

def main():
    # Setup argument parser infrastructure
    parser = argparse.ArgumentParser(description="Batch extract Mathlib theorems to JSON or TXT.")
    parser.add_argument(
        "--format", 
        type=str, 
        default="json", 
        choices=["json", "txt"],
        help="The file format structure to save your proofs into (choices: json, txt)"
    )
    args = parser.parse_args()

    print(f"Scanning Mathlib directory (Format selected: {args.format.upper()})...")
    lean_files = collect_lean_files(MATHLIB_SRC_DIR)
    total_files = len(lean_files)
    print(f"Found {total_files} Lean source files to process.")

    for idx, lean_file in enumerate(lean_files, 1):
        module_name = path_to_module_name(lean_file, MATHLIB_SRC_DIR)
        
        # Build file target destination replacing extension type seamlessly
        target_extension = f".{args.format}"
        output_path = OUTPUT_BASE_DIR / lean_file.relative_to(MATHLIB_SRC_DIR).with_suffix(target_extension)
        output_path.parent.mkdir(parents=True, exist_ok=True)

        print(f"[{idx}/{total_files}] Processing: {module_name} ... ", end="", flush=True)

        if output_path.exists() and output_path.stat().st_size > 0:
            print("Skipped (Already exists)")
            continue

        # Generate custom Lean execution context code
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
                print("Failed (No theorems found)")
        except subprocess.CalledProcessError:
            print(f"Compiler Error! Skipping file.")
            continue

    if TEMP_LEAN_FILE.exists():
        os.remove(TEMP_LEAN_FILE)
    print(f"\nProcessing complete! Your dataset is ready inside '{OUTPUT_BASE_DIR}/'")

if __name__ == "__main__":
    main()