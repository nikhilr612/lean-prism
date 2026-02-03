import LeanDag.Graph.Core

/-!
# Graph Module

This module provides constants and helpers for working with the unified graph types
(GraphNode, GraphEdge, GenericDag) defined in the protocol schema.

## Contents

- **Core**: Kind constants for nodes/edges, metadata helpers

## Usage

```lean
import LeanDag.Graph

open LeanDag.Graph

-- Use kind constants
let nodeKind := EffectKind.stateRead
let edgeKind := EdgeKind.dataFlow

-- Create effect metadata
let meta := mkEffectMetadata "λs. (s, s)" "λs. s"
```
-/
