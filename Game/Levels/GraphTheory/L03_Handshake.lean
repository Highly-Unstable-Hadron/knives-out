import Game.Metadata

World "GraphTheory"

Level 3

Title "Handshake Lemma"

namespace GraphTheoryGame

Introduction "
The total degree sum equals twice the number of edges.

Prove it by induction on the number of edges.

Take a look at `graph_induction` in your theorems tab.
```
induction G using graph_induction with
| empty =>
...
| hBridge G e no ih =>
    -- when the new edge is between the preexisting graph and a new vertex
...
| hSplit G e no ih =>
    -- when the new edge is between two vertices of the preexisting graph
    -- i.e. a cycle is created
...
```
"

/--
The sum of the degrees of the vertices is twice the number of the edges in a graph.
`theorem handshake_lemma (G : ConnectedGraph) : sumDegrees G = 2 * edgeCount G`
-/
TheoremDoc GraphTheoryGame.handshake_lemma as "handshake_lemma" in "GraphTheory"

Statement (G : ConnectedGraph) :
    sumDegrees G = 2 * edgeCount G := by
  induction G using graph_induction with
  | empty =>
      rw [sumDegrees, emptyGraph, edgeCount]
      change 0 = 2 * 0
      simp
  | hBridge G e hnotin ih =>
      rw [sumDegrees_addBridge hnotin, ih, edgeCount_addBridge hnotin]
      rw [Nat.mul_add]
  | hSplit G e hnotin ih =>
      rw [sumDegrees_splitFace hnotin, ih, edgeCount_splitFace hnotin]
      rw [Nat.mul_add]

/--
`edgeCount G` gives you the number of edges in graph G.
-/
DefinitionDoc Game.Common.GraphDefs.edgeCount as "edgeCount" in "GraphTheory"
/--
```
axiom edgeCount_addBridge {G : ConnectedGraph} {e : Edge} (h : e ∉ G.E) : edgeCount (addBridge G e) = edgeCount G + 1
```

`edgeCount_addBridge` is states that adding an edge to a graph increases its `edgeCount` (number of edges in the graph) by 1.
Doing `addBridge` also necessarily increases `vertexCount` by 1.

## Important:
Doing just `rw [edgeCount_addBridge]` forces you to prove `e ∉ G.E` later as that assumption is an argument
for `edgeCount_addBridge`. If you already have `h : e ∉ G.E` as a hypothesis, you can directly try
`rw [edgeCount_addBridge G e h]`. Providing all the arguments here means you don't have prove
separately `e ∉ G.E` later.
-/
TheoremDoc GraphTheoryGame.edgeCount_addBridge as "edgeCount_addBridge" in "GraphTheory"
/--
```
axiom edgeCount_splitFace {G : ConnectedGraph} {e : Edge} (h : e ∉ G.E) : edgeCount (splitFace G e) = edgeCount G + 1
```

`edgeCount_splitFace` is states that adding an edge to a graph increases its `edgeCount` (number of edges in the graph) by 1.
Doing `addBridge` also necessarily increases `vertexCount` by 1.

## Important:
Doing just `rw [edgeCount_splitFace]` forces you to prove `e ∉ G.E` later as that assumption is an argument
for `edgeCount_splitFace`. If you already have `h : e ∉ G.E` as a hypothesis, you can directly try
`rw [edgeCount_splitFace G e h]`. Providing all the arguments here means you don't have prove
separately `e ∉ G.E` later.
-/
TheoremDoc GraphTheoryGame.edgeCount_splitFace as "edgeCount_splitFace" in "GraphTheory"
/--
Helps you induct on graphs, one edge at a time. Use with the `induction` tactic as follows:
## Usage:
```
induction G using graph_induction with
| empty =>
    -- an empty graph with 1 vertex and 0 edges
    ...
| hBridge G e no ih =>
    -- when the new edge is between the preexisting graph and a new vertex
    ...
| hSplit G e no ih =>
    -- when the new edge is between two vertices of the preexisting graph
    -- i.e. a cycle is created
    ...
```
Immediately after the first line, the goal state will update to show the base case.
As soon as the base case is proven, the goal state will update to show the inductive case.
The induction assumption(s) will be usable as a named hypothesis (automatically named, visible above your goal state)
to prove the inductive case.
-/
TheoremDoc GraphTheoryGame.graph_induction as "graph_induction" in "GraphTheory"
/--
```
axiom sumDegrees_splitFace {G : ConnectedGraph} {e : Edge}
  (h : e ∉ G.E) :
  sumDegrees (addBridge G e) = sumDegrees G + 2
```
Adding one new edge (from a preexisting vertex in the graph to another preexisting vertex in the graph)
increases the total degree sum by 2.

## Important:
Doing just `rw [sumDegrees_splitFace]` forces you to prove `e ∉ G.E` later as that assumption is an argument
for `sumDegrees_splitFace`. If you already have `h : e ∉ G.E` as a hypothesis, you can directly try
`rw [sumDegrees_splitFace G e h]`. Providing all the arguments here means you don't have prove
separately `e ∉ G.E` later.
-/
TheoremDoc GraphTheoryGame.sumDegrees_splitFace as "sumDegrees_splitFace" in "GraphTheory"

NewTactic ring_nf intro induction apply
NewTheorem GraphTheoryGame.graph_induction GraphTheoryGame.edgeCount_addBridge
    GraphTheoryGame.edgeCount_splitFace GraphTheoryGame.sumDegrees_splitFace
    Nat.mul_comm Nat.mul_add Nat.add_mul Nat.add_comm Nat.add_assoc
NewDefinition Game.Common.GraphDefs.edgeCount Game.Common.GraphDefs.vertexCount
    Game.Common.GraphDefs.emptyGraph Game.Common.GraphDefs.splitFace

end GraphTheoryGame
