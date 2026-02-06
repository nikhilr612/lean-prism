import LeanPrism.SemanticTableau.InfoTreeParser
import LeanPrism.SemanticTableau.DiffComputation
import LeanPrism.SemanticTableau.Builder

/-!
# Semantic Tableau Module

This module provides proof visualization using semantic tableau style:
- **InfoTreeParser**: Extracts tactic steps from Lean's InfoTree
- **DiffComputation**: Computes diffs between proof states
- **Builder**: Builds GenericDag with display_style="proof"

## Usage

```lean
import LeanPrism.SemanticTableau

open LeanPrism.SemanticTableau

-- Parse proof steps from InfoTree
let steps ← parseProofSteps snap text

-- Build unified DAG
let dag := GenericDag.buildProof steps cursorPos definitionName
```
-/
