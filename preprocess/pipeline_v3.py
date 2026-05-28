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
    for the specified theorems, runs preprocessing normalization routines on them, and serializes
    their comprehensive AST + Type information to JSON.
    """
    
    def to_lean_name_construction(full_name):
        parts = full_name.split(".")
        expr = "Lean.Name.anonymous"
        for part in parts:
            expr = f'(Lean.Name.mkStr {expr} "{part}")'
        return expr

    names_list_str = ", ".join([to_lean_name_construction(name) for name in target_theorems])

    lean_code = f"""import {module_name}
import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 2000

open Lean Meta

/--
Phase 2: Unfold high-level automation lemmas.
-/
def unfoldAutomationLemmas (e : Expr) : MetaM Expr := do
  let isTacticalAux (n : Name) : Bool :=
    let s := n.toString
    if s.startsWith "inst" then false
    else s.contains "_simp_" || s.contains "_match_" || s.contains "_proof_"

  let transformFn (expr : Expr) : MetaM TransformStep := do
    match expr with
    | Expr.mdata _ b => return TransformStep.visit b
    | Expr.const n _ => 
        if isTacticalAux n then
            match (← unfoldDefinition? expr) with
            | some unfolded => return TransformStep.visit unfolded
            | none => return TransformStep.done expr
        else return TransformStep.done expr
    | _ => return TransformStep.done expr

  Meta.transform e (post := transformFn)

/--
Phase 3: Unfold automatically generated matcher equations.
-/
def unfoldGeneratedLemmas (e : Expr) : MetaM Expr := do
  let transformFn (expr : Expr) : MetaM TransformStep := do
    match expr with
    | Expr.const n _ => 
        let s := n.toString
        if s.contains "_match_" || s.contains "_cases" then
            match (← unfoldDefinition? expr) with
            | some unfolded => return TransformStep.visit unfolded 
            | none => return TransformStep.done expr
        else return TransformStep.done expr
    | _ => return TransformStep.done expr

  Meta.transform e (post := transformFn)

/--
Phase 4: Standardize congruence operators using Eq.mpr.
-/
def unfoldCongruence (e : Expr) : MetaM Expr := do
  let transformFn (expr : Expr) : MetaM TransformStep := do
    match expr with
    | Expr.const n _ => 
        let s := n.toString
        if s == "congrArg" || s == "congrFun" || s == "Eq.mpr" then
            match (← unfoldDefinition? expr) with
            | some unfolded => return TransformStep.visit unfolded
            | none => return TransformStep.done expr
        else return TransformStep.done expr
    | _ => return TransformStep.done expr

  Meta.transform e (post := transformFn)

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

/--
Recursively serializes a Lean Expr into an AST-structured JSON block including inferred Types.
Fixed: Properly double-escaped macro string interpolations so Python f-strings pass them to Lean untouched.
-/
partial def serializeExprAST (e : Expr) : MetaM String := do
  let typeExpr ← inferType e
  let ppType ← PrettyPrinter.ppExpr typeExpr
  let escapedType := escapeJsonString ppType.pretty
  
  let baseFields (kind : String) : String :=
    "\\"kind\\": \\"" ++ kind ++ "\\", \\"type\\": \\"" ++ escapedType ++ "\\""

  match e with
  | Expr.bvar idx => 
      return "{{" ++ baseFields "bvar" ++ ", \\"idx\\": " ++ s!"{{idx}}" ++ "}}"
  | Expr.fvar id => 
      return "{{" ++ baseFields "fvar" ++ ", \\"id\\": \\"" ++ id.name.toString ++ "\\"}}"
  | Expr.mvar id => 
      return "{{" ++ baseFields "mvar" ++ ", \\"id\\": \\"" ++ id.name.toString ++ "\\"}}"
  | Expr.sort u => 
      return "{{" ++ baseFields "sort" ++ ", \\"universe\\": \\"" ++ escapeJsonString (repr u).pretty ++ "\\"}}"
  | Expr.const name _ => 
      return "{{" ++ baseFields "const" ++ ", \\"name\\": \\"" ++ name.toString ++ "\\"}}"
  | Expr.app fn arg => do
      let subFn ← serializeExprAST fn
      let subArg ← serializeExprAST arg
      return "{{" ++ baseFields "app" ++ ", \\"fn\\": " ++ subFn ++ ", \\"arg\\": " ++ subArg ++ "}}"
  | Expr.lam name binderType body bi => do
      let subBinder ← serializeExprAST binderType
      let (createdFvarId, subBody) ← Meta.withLocalDecl name bi binderType fun fvar => do
        let instantiatedBody := body.instantiate1 fvar
        let b ← serializeExprAST instantiatedBody
        return (fvar.fvarId!.name.toString, b)
      return "{{" ++ baseFields "lam" ++ ", \\"var_name\\": \\"" ++ name.toString ++ "\\", \\"created_fvar\\": \\"" ++ createdFvarId ++ "\\", \\"binder_type\\": " ++ subBinder ++ ", \\"body\\": " ++ subBody ++ "}}"
  | Expr.forallE name binderType body bi => do
      let subBinder ← serializeExprAST binderType
      let (createdFvarId, subBody) ← Meta.withLocalDecl name bi binderType fun fvar => do
        let instantiatedBody := body.instantiate1 fvar
        let b ← serializeExprAST instantiatedBody
        return (fvar.fvarId!.name.toString, b)
      return "{{" ++ baseFields "forall" ++ ", \\"var_name\\": \\"" ++ name.toString ++ "\\", \\"created_fvar\\": \\"" ++ createdFvarId ++ "\\", \\"binder_type\\": " ++ subBinder ++ ", \\"body\\": " ++ subBody ++ "}}"
  | Expr.letE name type value body _ => do
      let subType ← serializeExprAST type
      let subVal ← serializeExprAST value
      let (createdFvarId, subBody) ← Meta.withLocalDecl name BinderInfo.default type fun fvar => do
        let instantiatedBody := body.instantiate1 fvar
        let b ← serializeExprAST instantiatedBody
        return (fvar.fvarId!.name.toString, b)
      return "{{" ++ baseFields "let" ++ ", \\"var_name\\": \\"" ++ name.toString ++ "\\", \\"created_fvar\\": \\"" ++ createdFvarId ++ "\\", \\"type_ast\\": " ++ subType ++ ", \\"value\\": " ++ subVal ++ ", \\"body\\": " ++ subBody ++ "}}"
  | Expr.lit l =>
      let litStr := match l with | Literal.natVal n => s!"{{n}}" | Literal.strVal s => s
      return "{{" ++ baseFields "lit" ++ ", \\"value\\": \\"" ++ escapeJsonString litStr ++ "\\"}}"
  | Expr.mdata _ b => serializeExprAST b
  | Expr.proj typeName idx structExpr => do
      let subStruct ← serializeExprAST structExpr
      return "{{" ++ baseFields "proj" ++ ", \\"type_name\\": \\"" ++ typeName.toString ++ "\\", \\"idx\\": " ++ s!"{{idx}}" ++ ", \\"struct\\": " ++ subStruct ++ "}}"

def runPreprocessingForModule (thmNames : List Name) (outputPath : String) : MetaM Unit := do
  let env ← getEnv
  let mut jsonObjects : List String := []
  
  let getKind (e : Expr) : String :=
    match e with
    | Expr.bvar .. => "BoundVariable" | Expr.fvar .. => "FreeVariable"
    | Expr.mvar .. => "MetaVariable"  | Expr.sort .. => "Sort"
    | Expr.const .. => "Constant"      | Expr.app .. => "Application"
    | Expr.lam .. => "Lambda"          | Expr.forallE .. => "Forall"
    | Expr.letE .. => "Let"            | Expr.lit .. => "Literal"
    | Expr.mdata .. => "MetadataWrapper"| Expr.proj .. => "Projection"

  for name in thmNames do
    match env.find? name with
    | some (ConstantInfo.thmInfo info) => do
        let rawProof := info.value
        let preprocessedProof ← preprocess rawProof
        
        let isChanged := rawProof != preprocessedProof
        let isChangedStr := if isChanged then "true" else "false"
        
        let kindRaw := getKind rawProof
        let kindPreprocessed := getKind preprocessedProof
        
        let ppType ← PrettyPrinter.ppExpr info.type
        let ppRaw ← PrettyPrinter.ppExpr rawProof
        let ppPreprocessed ← PrettyPrinter.ppExpr preprocessedProof
        
        let escapedType := escapeJsonString ppType.pretty
        let escapedRaw := escapeJsonString ppRaw.pretty
        let escapedPreprocessed := escapeJsonString ppPreprocessed.pretty
        
        -- Serialize structural AST trees directly from Lean core objects
        let goalTypeAst ← serializeExprAST info.type
        let proofExprAst ← serializeExprAST preprocessedProof
        
        let jsonItem := "{{\\"name\\": \\"" ++ name.toString ++ "\\", " ++
          "\\"statement\\": \\"" ++ escapedType ++ "\\", " ++
          "\\"is_changed\\": " ++ isChangedStr ++ ", " ++
          "\\"kind_raw\\": \\"" ++ kindRaw ++ "\\", " ++
          "\\"kind_preprocessed\\": \\"" ++ kindPreprocessed ++ "\\", " ++
          "\\"raw_proof\\": \\"" ++ escapedRaw ++ "\\", " ++
          "\\"preprocessed_proof\\": \\"" ++ escapedPreprocessed ++ "\\", " ++
          "\\"theorem_type_ast\\": " ++ goalTypeAst ++ ", " ++
          "\\"proof_expr_ast\\": " ++ proofExprAst ++ "}}"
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
    parser = argparse.ArgumentParser(description="Incremental Preprocessing Pipeline with explicit AST and Type metadata extraction.")
    parser.add_argument("--file", type=str, required=True, help="Path to the extracted JSON file.")
    args = parser.parse_args()

    input_json_path = Path(args.file).resolve()
    if not input_json_path.exists():
        print(f"Error: Target file {input_json_path} does not exist.")
        return

    print(f"Found 1 extracted file to process.")
    print(f"Processing: {input_json_path.name} ... ", end="", flush=True)

    with open(input_json_path, "r", encoding="utf-8") as f:
        try:
            data = json.load(f)
        except json.JSONDecodeError:
            print("Failed (Malformed input JSON)")
            return

    if not data:
        print("Skipped (Empty dataset)")
        return

    parts = input_json_path.with_suffix("").parts
    if "Mathlib_Extracted" in parts:
        idx = parts.index("Mathlib_Extracted")
        module_relative_parts = parts[idx+1:]
    else:
        module_relative_parts = parts[-2:] 
        
    module_name = "Mathlib." + ".".join(module_relative_parts)
    theorem_names = [item["name"] for item in data if "name" in item]

    relative_output_path = Path(*module_relative_parts).with_suffix(".json")
    output_json_path = PREPROCESSED_BASE_DIR / relative_output_path
    output_json_path.parent.mkdir(parents=True, exist_ok=True)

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
            print(f"Saved to {output_json_path}")
            with open(output_json_path, "r", encoding="utf-8") as out_f:
                processed_data = json.load(out_f)
                changed_items = [i["name"] for i in processed_data if i.get("is_changed") == True]
                print(f" -> Total Theorems: {len(processed_data)}")
                print(f" -> Rich ASTs Serialized: {len(processed_data)}")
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