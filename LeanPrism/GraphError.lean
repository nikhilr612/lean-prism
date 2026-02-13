import Lean

open Lean.Lsp

namespace LeanPrism

inductive GraphError where
  | noTermAtPosition (position : Position) (termCount : Nat)
  | noRuleApplies (position : Position)
  | depthLimitExceeded (limit : Nat)
  | proofParsingFailed
  | emptyTraversal (position : Position)
  | elaborationFailed
  | noTreesAvailable
  deriving Repr

instance : ToString GraphError where
  toString
    | .noTermAtPosition pos n =>
      s!"No term at position {pos.line}:{pos.character} ({n} candidates)"
    | .noRuleApplies pos =>
      s!"No rule applies at {pos.line}:{pos.character}"
    | .depthLimitExceeded limit =>
      s!"Depth limit {limit} exceeded"
    | .proofParsingFailed =>
      "Proof parsing failed: no tactic info nodes found"
    | .emptyTraversal pos =>
      s!"Empty traversal at {pos.line}:{pos.character}"
    | .elaborationFailed =>
      "Elaboration failed"
    | .noTreesAvailable =>
      "No info trees available"

end LeanPrism
