import LeanDag.EffectFlow.Core
import LeanDag.EffectFlow.Extension
import LeanDag.EffectFlow.Builtin
import LeanDag.EffectFlow.Traverse
import LeanDag.EffectFlow.Builder

/-!
# Effect Flow Analysis Framework

This module provides an extensible framework for analyzing monadic code and
extracting forward/backward interpretations inspired by Aeneas.

## Architecture

- **Core**: Basic types (`EffectRule`, `AnalyzeResult`)
- **Extension**: Environment extension and `@[effect_rule]` attribute
- **Builtin**: Built-in rules for StateM, Except, bind, etc.
- **Traverse**: Main traversal functions
- **Builder**: Builds GenericDag with display_style="effectflow"

## Usage

```lean
import LeanDag.EffectFlow

open LeanDag.EffectFlow

-- Analyze an expression
let nodes ← analyze expr lctx

-- Build a GenericDag
let dag ← Builder.computeEffectFlowDag snap position
```
-/
