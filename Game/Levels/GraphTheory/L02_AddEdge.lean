import Game.Metadata

World "GraphTheory"

Level 2

Title "Adding One Edge"

namespace GraphTheoryGame
Introduction
"
We know what happens to the total degree sum when we add an edge.
Use the helper lemma.
"

/--
EASY
-/
Statement
  (G : ConnectedGraph) (e : Edge) (h : e ∉ G.E) :
  sumDegrees (addBridge G e) = sumDegrees G + 2 := by
  Hint "Check your unlocked theorems"
  rw [sumDegrees_addBridge h]

Conclusion ":)"

/--
```
def degree (G : ConnectedGraph) (v : Nat) : Nat := (G.E.filter (fun e => incident v e)).card
```
`degree G v` where `G` is a graph and `v` is a vertex gives you the number of edges which have `v` as one of their endpoints.
-/
DefinitionDoc Game.Common.GraphDefs.degree as "degree" in "GraphTheory"
/--
```
structure ConnectedGraph where
  V : Finset Nat
  E : Finset Edge
  faceCount : Nat
```
A graph is a set of vertices V (each vertex represented as a natural number) and a set of edges E
(each edge represented by an ordered pair `(a, b)` where `a != b`. See the definition of Edge for more info)

A connected graph is a graph where all there exists a path between every pair of vertices. We only deal
with connected graphs in this world.

For a graph `G`, you can access its vertex set so: `G.V`, and its edge set so: `G.E`.
-/
DefinitionDoc Game.Common.GraphDefs.ConnectedGraph as "ConnectedGraph" in "GraphTheory"
/--
```
structure Edge where
  fst : Nat
  snd : Nat
  hne : fst ≠ snd
```
Edges are ordered pairs of natural numbers `(fst, snd)` where `fst != snd`.
`fst` indicates the vertex the edge arises out of and `snd` indicates the vertex the edge goes into.
-/
DefinitionDoc Game.Common.GraphDefs.Edge as "Edge" in "GraphTheory"
/--
```
axiom sumDegrees_addBridge {G : ConnectedGraph} {e : Edge}
  (h : e ∉ G.E) :
  sumDegrees (addBridge G e) = sumDegrees G + 2
```
Adding one new edge (from the preexisting graph to a new vertex) increases the total degree sum by 2.

## Important:
Doing just `rw [sumDegrees_addBridge]` forces you to prove `e ∉ G.E` later as that assumption is an argument
for `sumDegrees_addBridge`. If you already have `h : e ∉ G.E` as a hypothesis, you can directly try
`rw [sumDegrees_addBridge G e h]`. Providing all the arguments here means you don't have prove
separately `e ∉ G.E` later.
-/
TheoremDoc GraphTheoryGame.sumDegrees_addBridge as "sumDegrees_addBridge" in "GraphTheory"
/--
```
def addBridge (G : ConnectedGraph) (e : Edge) : ConnectedGraph :=
{
  V := insert e.snd G.V
  E := insert e G.E
  faceCount := G.faceCount
}
```

Adds a **bridge** connecting a new vertex to the existing graph.

This operation inserts one new edge and one new vertex, but **does not** create any new faces.

Intuitively,

```
Before:            After:

+--------+         +--------+
|        |         |        |
|        |    →    |        |----•
|        |         |        |
+--------+         +--------+
```

The new edge attaches a fresh leaf to the graph, so no cycles (and therefore no new faces) are created.

See also:

* `vertexCount_addBridge`
* `edgeCount_addBridge`
* `faceCount_addBridge`
-/
DefinitionDoc Game.Common.GraphDefs.addBridge as "addBridge" in "Graph Theory"

NewTactic rw nth_rewrite exact apply
NewDefinition Game.Common.GraphDefs.degree Game.Common.GraphDefs.ConnectedGraph Game.Common.GraphDefs.Edge
  Game.Common.GraphDefs.addBridge
NewTheorem GraphTheoryGame.sumDegrees_addBridge

Conclusion "
## Fri 11:44
### Email

From: Turing Award Committee

To: Terence Tao

We are interested in recognizing your recent work on formalizing complexity theory in Lean...

### Reply

From: Terence Tao

To: Turing Award Committee

Thank you so much for this award, I'm deeply honored to...

### Email

From: Euler

To: Gauss

Did you hear the news?  Tao has won the Turing Award, apparently.  I remember a time when the
entire world had its attention on me, the genius mathematician.  The prodigy.  The mastermind.
... have I grown too old already?

### Reply

From: Gauss

To: Euler

Yeah no shit
"

end GraphTheoryGame
