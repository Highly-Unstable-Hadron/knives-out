import Game.Metadata

World "GraphTheory"

Level 3

Title "Handshake Lemma"

namespace GraphTheoryGame
Introduction
"
The total degree sum equals twice the number of edges.

Prove it by induction on the number of edges.
"

/--
The sum of the degrees of the vertices is twice the number of the edges in a graph.
`theorem handshake_lemma (G : Graph) : sumDegrees G = 2 * edgeCount G`
-/
TheoremDoc GraphTheoryGame.handshake_lemma as "handshake_lemma" in "GraphTheory"

Statement handshake_lemma
  (G : Graph) : sumDegrees G = 2 * edgeCount G := by
  induction G using graph_induction with
  | h0 =>
      rw [sumDegrees, emptyGraph, edgeCount]
      change 0 = 2 * 0
      simp
  | hstep G e hnotin ih =>
      rw [sumDegrees_addEdge, ih]
      rw [edgeCount_addEdge]
      ring_nf
      exact hnotin
      exact hnotin

/--
`edgeCount G` gives you the number of edges in graph G.
-/
DefinitionDoc Game.Common.GraphDefs.edgeCount as "edgeCount" in "GraphTheory"
/--
`axiom edgeCount_addEdge (G : Graph) (e : Edge) (h : e ∉ G.E) : edgeCount (addEdge G e) = edgeCount G + 1`

`edgeCount_addEdge` is states that adding an edge to a graph increases its `edgeCount` (number of edges in the graph) by 1.

## Important:
Doing just `rw [edgeCount_addEdge]` forces you to prove `e ∉ G.E` later as that assumption is an argument
for `edgeCount_addEdge`. If you already have `h : e ∉ G.E` as a hypothesis, you can directly try
`rw [edgeCount_addEdge G e h]`. Providing all the arguments here means you don't have prove
separately `e ∉ G.E` later.
-/
TheoremDoc GraphTheoryGame.edgeCount_addEdge as "edgeCount_addEdge" in "GraphTheory"
/--
Helps you induct on graphs, one edge at a time. Use with the `induction` tactic as follows:
## Usage:
```
induction G using graph_induction
... (base case)
... (inductive step)
```
Immediately after the first line, the goal state will update to show the base case.
As soon as the base case is proven, the goal state will update to show the inductive case.
The induction assumption(s) will be usable as a named hypothesis (automatically named, visible above your goal state)
to prove the inductive case.
-/
TheoremDoc GraphTheoryGame.graph_induction as "graph_induction" in "GraphTheory"

NewTactic ring_nf intro induction apply
NewTheorem GraphTheoryGame.graph_induction GraphTheoryGame.edgeCount_addEdge Nat.mul_comm Nat.mul_add
    Nat.add_mul Nat.add_comm Nat.comm_add Nat.add_assoc
NewDefinition Game.Common.GraphDefs.edgeCount

end GraphTheoryGame
