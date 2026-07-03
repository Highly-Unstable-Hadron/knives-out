import Game.Metadata
import Game.Levels.GraphTheory.L05_SplitFace

World "GraphTheory"

Level 6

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

/--
HARD
-/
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

NewTactic ring_nf intro induction
NewTheorem GraphTheoryGame.graph_induction GraphTheoryGame.sumDegrees_splitFace
    Nat.mul_comm Nat.mul_add Nat.add_mul

Conclusion "
## Sat 5:41
Terence Tao was brought dead to the hospital by Ramanujan and Moksh, an hour after violent spasms
and screaming.

## Sat 7:43
Everyone reaches the hospital after hearing the news. All of them are in shock.

Or is it just most of them?

## Mon 11:23
NSL is dead.

## Mon 17:22
Vasu is dead.

What is happening??"

end GraphTheoryGame
