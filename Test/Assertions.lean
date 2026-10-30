import Lean
import LeanPrism.Protocol

namespace Test.Assertions

open LeanPrism

/-! ## Basic Assertions -/

def assertEqual [BEq α] [ToString α] (name : String) (actual expected : α) : IO Unit := do
  if actual == expected then
    IO.println s!"  ✓ {name}"
  else
    IO.println s!"  ✗ {name}"
    IO.println s!"    expected: {expected}"
    IO.println s!"    actual:   {actual}"
    throw <| IO.userError s!"Test failed: {name}"

def assertTrue (name : String) (condition : Bool) : IO Unit := do
  if condition then
    IO.println s!"  ✓ {name}"
  else
    IO.println s!"  ✗ {name}: condition was false"
    throw <| IO.userError s!"Test failed: {name}"

def assertSome (name : String) (opt : Option α) : IO Unit := do
  if opt.isSome then
    IO.println s!"  ✓ {name}"
  else
    IO.println s!"  ✗ {name}: expected Some, got None"
    throw <| IO.userError s!"Test failed: {name}"

def assertNone (name : String) (opt : Option α) : IO Unit := do
  if opt.isNone then
    IO.println s!"  ✓ {name}"
  else
    IO.println s!"  ✗ {name}: expected None, got Some"
    throw <| IO.userError s!"Test failed: {name}"

def assertNonEmpty [Inhabited α] (name : String) (arr : Array α) : IO Unit := do
  if arr.size > 0 then
    IO.println s!"  ✓ {name}"
  else
    IO.println s!"  ✗ {name}: expected non-empty array"
    throw <| IO.userError s!"Test failed: {name}"

def requireFile (path : System.FilePath) : IO Unit := do
  unless ← path.pathExists do
    throw <| IO.userError s!"Required file not found: {path}"

def requireBinary (path : System.FilePath) : IO Unit := do
  unless ← path.pathExists do
    throw <| IO.userError s!"Required binary not found: {path}. Run 'lake build lean-prism' first."

def containsSubstring (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

def printSection (title : String) : IO Unit := do
  IO.println ""
  IO.println "══════════════════════════════════════════════════════════════"
  IO.println s!"  {title}"
  IO.println "══════════════════════════════════════════════════════════════"

def printSubsection (title : String) : IO Unit := do
  IO.println s!"\n  [{title}]"

end Test.Assertions

/-! ## GenericDag Assertion Methods -/

namespace LeanPrism.GenericDag

open Lean (Json toJson)
open Test.Assertions (containsSubstring)

def assertNotEmpty (dag : GenericDag) (name : String) : IO Unit := do
  if dag.nodes.isEmpty then
    IO.println s!"  ✗ {name}: DAG is empty (0 nodes)"
    throw <| IO.userError s!"Test failed: {name} - DAG is empty"
  else
    IO.println s!"  ✓ {name}: DAG has {dag.nodes.size} node(s)"

def assertHasNodeKind (dag : GenericDag) (name : String) (kind : String) : IO Unit := do
  let hasKind := dag.nodes.any fun node => node.kind == some kind
  if hasKind then
    IO.println s!"  ✓ {name}: found node kind '{kind}'"
  else
    let kinds := dag.nodes.filterMap (·.kind) |>.toList
    IO.println s!"  ✗ {name}: no node with kind '{kind}'"
    IO.println s!"    found kinds: {kinds}"
    throw <| IO.userError s!"Test failed: {name}"

def assertNoDebruijnIndices (dag : GenericDag) (name : String) : IO Unit := do
  let mut found : Array (Nat × String) := #[]
  for node in dag.nodes do
    let content := node.content.toPlainText
    if containsSubstring content "#0" || containsSubstring content "#1" ||
       containsSubstring content "#2" || containsSubstring content "#3" then
      found := found.push (node.id, content)
  if found.isEmpty then
    IO.println s!"  ✓ {name}: no de Bruijn indices in node content"
  else
    IO.println s!"  ✗ {name}: found de Bruijn indices in {found.size} node(s)"
    for (id, content) in found.toList.take 3 do
      IO.println s!"    node {id}: {content.take 50}..."
    throw <| IO.userError s!"Test failed: {name}"

def assertValidParentRefs (dag : GenericDag) (name : String) : IO Unit := do
  let nodeIds := dag.nodes.map (·.id) |>.toList
  let mut invalid : Array (Nat × Nat) := #[]
  for node in dag.nodes do
    if let some parentId := node.parent then
      unless nodeIds.contains parentId do
        invalid := invalid.push (node.id, parentId)
  if invalid.isEmpty then
    IO.println s!"  ✓ {name}: all parent references are valid"
  else
    IO.println s!"  ✗ {name}: {invalid.size} invalid parent reference(s)"
    for (nodeId, parentId) in invalid.toList.take 3 do
      IO.println s!"    node {nodeId} references non-existent parent {parentId}"
    throw <| IO.userError s!"Test failed: {name}"

def assertMinNodeCount (dag : GenericDag) (name : String) (minCount : Nat) : IO Unit := do
  if dag.nodes.size >= minCount then
    IO.println s!"  ✓ {name}: DAG has {dag.nodes.size} nodes (>= {minCount})"
  else
    IO.println s!"  ✗ {name}: expected at least {minCount} nodes, got {dag.nodes.size}"
    throw <| IO.userError s!"Test failed: {name}"

def bindingNames (dag : GenericDag) : List String :=
  dag.nodes.toList.flatMap fun node =>
    let bindings := ((toJson node).getObjValD "metadata").getObjValAs? (Array Json) "bindings"
      |>.toOption |>.getD #[]
    bindings.toList.filterMap fun binding => (binding.getObjValAs? String "name").toOption

def assertBindingNamesWithin (dag : GenericDag) (name : String) (allowedNames : List String) : IO Unit := do
  let unexpectedNames := (bindingNames dag).eraseDups.filter (!allowedNames.contains ·)
  if unexpectedNames.isEmpty then
    IO.println s!"  ✓ {name}: every binding is one of {allowedNames}"
  else
    IO.println s!"  ✗ {name}: unexpected bindings {unexpectedNames}"
    throw <| IO.userError s!"Test failed: {name}"

def assertJsonLacks (dag : GenericDag) (name : String) (fragment : String) : IO Unit := do
  if containsSubstring (toJson dag).compress fragment then
    IO.println s!"  ✗ {name}: graph JSON contains '{fragment}'"
    throw <| IO.userError s!"Test failed: {name}"
  else
    IO.println s!"  ✓ {name}: graph JSON does not contain '{fragment}'"

def assertBranchWithArms (dag : GenericDag) (name : String) (minimumArms : Nat) : IO Unit := do
  let branchArmCounts := dag.nodes.toList.filterMap fun node =>
    if node.kind == some "effectBranch" then some node.edges.size else none
  if branchArmCounts.any (· >= minimumArms) then
    IO.println s!"  ✓ {name}: a branch node has at least {minimumArms} arms"
  else
    IO.println s!"  ✗ {name}: branch arm counts {branchArmCounts}, expected one with at least {minimumArms}"
    throw <| IO.userError s!"Test failed: {name}"

def assertEdgeLabel (dag : GenericDag) (name : String) (label : String) : IO Unit := do
  let edgeLabels := dag.nodes.toList.flatMap fun node => node.edges.toList.filterMap (·.label)
  if edgeLabels.contains label then
    IO.println s!"  ✓ {name}: an edge is labelled '{label}'"
  else
    IO.println s!"  ✗ {name}: no edge labelled '{label}', found {edgeLabels.eraseDups}"
    throw <| IO.userError s!"Test failed: {name}"

def assertNodeKindOnLine (dag : GenericDag) (name : String) (kind : String) (line : Nat) : IO Unit := do
  let kindLines := dag.nodes.toList.filterMap fun node =>
    if node.kind == some kind then some node.position.line else none
  if kindLines.contains line then
    IO.println s!"  ✓ {name}: a '{kind}' node is on line {line}"
  else
    IO.println s!"  ✗ {name}: '{kind}' nodes are on lines {kindLines}, expected line {line}"
    throw <| IO.userError s!"Test failed: {name}"

def assertNodeKindCount (dag : GenericDag) (name : String) (kind : String) (expectedCount : Nat) : IO Unit := do
  let actualCount := (dag.nodes.filter (·.kind == some kind)).size
  if actualCount == expectedCount then
    IO.println s!"  ✓ {name}: {actualCount} '{kind}' node(s)"
  else
    IO.println s!"  ✗ {name}: expected {expectedCount} '{kind}' node(s), got {actualCount}"
    throw <| IO.userError s!"Test failed: {name}"

def assertNodeKindSpansLine (dag : GenericDag) (name : String) (kind : String) (line : Nat) : IO Unit := do
  let spans := dag.nodes.toList.filterMap fun node =>
    if node.kind == some kind then some (node.position.line, node.endPosition.map (·.line)) else none
  if spans.contains (line, some line) then
    IO.println s!"  ✓ {name}: a '{kind}' node spans exactly line {line}"
  else
    IO.println s!"  ✗ {name}: '{kind}' nodes span {spans}, expected one on exactly line {line}"
    throw <| IO.userError s!"Test failed: {name}"

end LeanPrism.GenericDag
