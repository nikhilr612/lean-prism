import LeanDag.DataFlow.Types
import LeanDag.DataFlow.Rule
import LeanDag.DataFlow.RuleRegistry
import LeanDag.DataFlow.TermPatterns
import LeanDag.DataFlow.Traverse
import LeanDag.DataFlow.Builder

/-!
# Data Flow Decomposition Framework

This module provides an extensible framework for decomposing Lean expressions
into data flow graphs, inspired by semantic tableaux rules for logical connectives.

## Architecture

- **Core**: Basic types (`NodeKind`, `ProtoNode`, `DecomposeResult`)
- **Rule**: The `Rule` structure and rule construction helpers
- **Extension**: Environment extension and `@[dataflow_rule]` attribute
- **Builtin**: Built-in rules for let, lambda, if, match, etc.
- **Traverse**: Main traversal functions

## Usage

### Using Built-in Rules

```lean
import LeanDag.DataFlow

open LeanDag.DataFlow

-- Decompose an expression
#check decompose -- Expr → LocalContext → MetaM (Array ProtoNode)
#check decomposeForVisualization -- Expr → LocalContext → MetaM (Array ProtoNode)
```

### Adding Custom Rules

```lean
import LeanDag.DataFlow

open LeanDag.DataFlow

-- Define a custom rule
def myCustomRule : Rule where
  name := `MyProject.myRule
  priority := 85  -- Between built-in rules
  matches e := e.isAppOf ``MyFunction
  decompose e lctx := do
    -- Custom decomposition logic
    return some { nodes := #[...], children := some #[...] }

-- Register at module initialization
initialize do
  registerRule myCustomRule
```

## Extension Points

1. **New expression forms**: Add rules with appropriate priority
2. **Override built-in behavior**: Use higher priority than default (100)
3. **Custom visualization**: Use `decomposeForVisualization` as a model
-/
