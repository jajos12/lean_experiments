import os
import subprocess
from pathlib import Path

# Setup root paths relative to where you run this script
MATHLIB_SRC_DIR = Path("Mathlib")
OUTPUT_BASE_DIR = Path("Mathlib_Extracted")
TEMP_LEAN_FILE = Path("dynamic_exporter.lean")  # Keeps it clean in the current execution folder

# Ensure temporary execution directory exists
TEMP_LEAN_FILE.parent.mkdir(parents=True, exist_ok=True)

def collect_lean_files(src_dir):
    """Finds all .lean files in the Mathlib directory tree."""
    return list(src_dir.glob("**/*.lean"))

def path_to_module_name(lean_file_path, src_dir):
    """
    Converts a path like '../Mathlib/Algebra/GradedMonoid.lean'
    cleanly into 'Mathlib.Algebra.GradedMonoid' by stripping parent directory path fragments.
    """
    relative_path = lean_file_path.relative_to(src_dir.parent)
    parts = relative_path.with_suffix("").parts
    return ".".join(parts)

def generate_lean_script(module_name, txt_output_path):
    """Generates a temporary Lean file with a clean module import and eval rule."""
    # FIX: Ensure {module_name} is a clean string like Mathlib.Algebra.GradedMonoid
    lean_code = f"""import {module_name}
import Lean

open Lean Meta

def exportTheoremsToFile (targetModuleName : Name) (outputPath : String) : MetaM Unit := do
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
          | ConstantInfo.thmInfo info => (name, info.value) :: acc
          | _ => acc
        else acc

      let mut fileContent := ""
      for (name, val) in moduleTheorems do
        let ppStr ← PrettyPrinter.ppExpr val
        fileContent := fileContent ++ s!"THEOREM NAME: {{name}}\\n"
        fileContent := fileContent ++ s!"IS LAMBDA: {{val.isLambda}} | IS APP: {{val.isApp}}\\n"
        fileContent := fileContent ++ s!"FULL PROOF TERM:\\n{{ppStr.pretty}}\\n"
        fileContent := fileContent ++ s!"---------------------------------------------------------\\n\\n"

      IO.FS.writeFile outputPath fileContent
      IO.println s!"SUCCESS: {{moduleTheorems.length}} theorems extracted."

#eval! exportTheoremsToFile `{module_name} "{txt_output_path.as_posix()}"
"""
    with open(TEMP_LEAN_FILE, "w", encoding="utf-8") as f:
        f.write(lean_code)

def main():
    print("Scanning Mathlib directory...")
    lean_files = collect_lean_files(MATHLIB_SRC_DIR)
    total_files = len(lean_files)
    print(f"Found {total_files} Lean source files to process.")

    for idx, lean_file in enumerate(lean_files, 1):
        # Extract clean module namespace structure starting with Mathlib.
        module_name = path_to_module_name(lean_file, MATHLIB_SRC_DIR)
        
        # Determine clean text file output directory layout path
        txt_output_path = OUTPUT_BASE_DIR / lean_file.relative_to(MATHLIB_SRC_DIR).with_suffix(".txt")
        txt_output_path.parent.mkdir(parents=True, exist_ok=True)

        print(f"[{idx}/{total_files}] Processing: {module_name} ... ", end="", flush=True)

        # Skip if file already extracted to avoid processing from scratch on re-run
        if txt_output_path.exists() and txt_output_path.stat().st_size > 0:
            print("Skipped (Already exists)")
            continue

        # 1. Write the clean dynamic script file
        generate_lean_script(module_name, txt_output_path)

        # 2. Invoke the Lean compiler within Lake environmental shell configuration safely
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
                print("Failed (No constants found)")
        except subprocess.CalledProcessError as e:
            print(f"Compiler Error! Skipping file.")
            # Print the actual error message to help debug if things still crash
            # print(f"DEBUG Error output:\n{e.stderr}") 
            continue

    # Clean up transient execution pipeline helper file
    if TEMP_LEAN_FILE.exists():
        os.remove(TEMP_LEAN_FILE)
    print("\nProcessing complete! Target structural topological dataset is ready inside 'Mathlib_Extracted/'")

if __name__ == "__main__":
    main()