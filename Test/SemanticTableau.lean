import Lean
import LeanPrism
import LeanPrism.Generator

open Lean LeanPrism LeanPrism.Generator

private def nodeContent (node : GraphNode) : String := node.content.toPlainText

private def elaborateDag (code : String) (line col : Nat) : IO GenericDag := do
  match ← elaborateAndComputeDag code line col with
  | .ok dag => return dag
  | .error e => throw <| IO.userError s!"No DAG at ({line}, {col}): {e}"

private def semicolonMergeCode :=
  "import Init\ntheorem add_zero_both : ∀ n, 0 + n = n ∧ n + 0 = n := by\n  intro n; constructor <;> simp\n"

#eval show IO Unit from do
  let dag ← elaborateDag semicolonMergeCode 2 17

  let nodeIds := dag.nodes.map (·.id) |>.toList
  for node in dag.nodes do
    if let some p := node.parent then
      unless nodeIds.contains p do
        throw <| IO.userError s!"node {node.id} references invalid parent {p}"

  let semicolonNodes := dag.nodes.filter fun n => nodeContent n == "<;>"
  unless semicolonNodes.size == 1 do
    throw <| IO.userError s!"expected 1 <;> node, got {semicolonNodes.size}"

  let semicolonId := semicolonNodes[0]!.id
  let parents := dag.nodes.filter fun n => n.edges.any fun e => e.target == semicolonId
  unless parents.size > 1 do
    throw <| IO.userError s!"expected <;> to have multiple parents, got {parents.size}"

  let simpNodes := dag.nodes.filter fun n => nodeContent n == "simp"
  unless simpNodes.size == 1 do
    throw <| IO.userError s!"expected 1 merged simp node, got {simpNodes.size}"
