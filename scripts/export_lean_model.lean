import GeneralFieldTheory

/-!
Export of the graph model used by the Lean formalization: the vertex numbering
(`vertexOrder`), the edge relation (`EdgeB`) and the flux edges (`fluxEdges`)
for the levels `1, ..., N`. Run with

  lake env lean --run scripts/export_lean_model.lean N > computational/data/lean_model.json

and compare with the Python graph builder by `computational/check_lean_model.py`.
-/

open EvgenyTheorem

def ptStr (p : ℕ × ℕ) : String := "[" ++ toString p.1 ++ "," ++ toString p.2 ++ "]"

def pairStr (e : (ℕ × ℕ) × (ℕ × ℕ)) : String := "[" ++ ptStr e.1 ++ "," ++ ptStr e.2 ++ "]"

def listStr {α : Type} (f : α → String) (l : List α) : String :=
  "[" ++ ",".intercalate (l.map f) ++ "]"

def edgesOf (m : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let vs := vertexOrder m
  vs.flatMap fun p =>
    vs.filterMap fun q =>
      if EdgeB m p.1 p.2 q.1 q.2 then some (p, q) else none

def levelJson (m : ℕ) : String :=
  "{\"m\":" ++ toString m ++
  ",\"vertices\":" ++ listStr ptStr (vertexOrder m) ++
  ",\"edges\":" ++ listStr pairStr (edgesOf m) ++
  ",\"flux\":" ++ listStr pairStr (fluxEdges m) ++ "}"

def main (args : List String) : IO Unit := do
  let top := match args.head? with
    | some s => s.toNat!
    | none => 5
  IO.println ("[" ++ ",".intercalate ((List.range top).map fun i => levelJson (i + 1)) ++ "]")
