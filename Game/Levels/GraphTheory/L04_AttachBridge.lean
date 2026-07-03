import Game.Metadata
import Game.Levels.GraphTheory.L03_EulerCharacteristic

World "GraphTheory"

Level 4

Title "Attaching a Bridge"

namespace GraphTheoryGame

Introduction "
In the previous level, we introduced the **Euler characteristic**

χ = V - E + F.

To prove Euler's Formula, we will show that this quantity never changes while constructing a graph.

The first construction is **adding a bridge**. This operation

• adds one new vertex,
• adds one new edge,
• leaves the number of faces unchanged.

Show that these changes cancel out, so the Euler characteristic stays exactly the same.
"

/--
```
axiom vertexCount_addBridge (h : e ∉ G.E) :
vertexCount (addBridge G e)
=
vertexCount G + 1
```

Adding a bridge introduces exactly one new vertex.
-/
TheoremDoc GraphTheoryGame.vertexCount_addBridge as "vertexCount_addBridge" in "GraphTheory"

/--
```
axiom edgeCount_addBridge
{G : ConnectedGraph}
{e : Edge}
(h : e ∉ G.E) :
edgeCount (addBridge G e)
=
edgeCount G + 1
```

Adding a bridge also introduces exactly one new edge.

## Important:
Doing just `rw [edgeCount_addBridge]` forces you to prove `e ∉ G.E` later as that assumption is an argument
for `edgeCount_addBridge`. If you already have `h : e ∉ G.E` as a hypothesis, you can directly try
`rw [edgeCount_addBridge G e h]`. Providing all the arguments here means you don't have prove
separately `e ∉ G.E` later.
-/
TheoremDoc GraphTheoryGame.edgeCount_addBridge as "edgeCount_addBridge" in "GraphTheory"

/--
```
axiom faceCount_addBridge (h : e ∉ G.E) :
(addBridge G e).faceCount
=
G.faceCount
```

Adding a bridge does **not** create any new faces.
-/
TheoremDoc GraphTheoryGame.faceCount_addBridge as "faceCount_addBridge" in "GraphTheory"

/--
```
axiom add_x_sub (y a x : Nat) :
  y + a - x - a = y - x
```

A helper theorem for simplifying expressions involving subtraction.
-/
TheoremDoc GraphTheoryGame.add_x_sub as "add_x_sub" in "Misc"
/--
```
axiom neg_dist (a b c : Nat) :
  a - (b + c) = a - b - c
```

Distribute the negative sign over addition
-/
TheoremDoc GraphTheoryGame.neg_dist as "neg_dist" in "Misc"
/--
`edgeCount G` gives you the number of edges in graph G.
-/
DefinitionDoc Game.Common.GraphDefs.edgeCount as "edgeCount" in "GraphTheory"
/--
`vertexCount G` gives you the number of vertices in graph G.
-/
DefinitionDoc Game.Common.GraphDefs.vertexCount as "vertexCount" in "GraphTheory"
/--
```
theorem bridge_preserves_euler
  (G : ConnectedGraph)
  (e : Edge)
  (h : e ∉ G.E) :
  eulerCharacteristic (addBridge G e)
    =
  eulerCharacteristic G
```
The Euler characteristic is an invariant upon adding an edge to a new vertex from the preexisting
graph.  See `eulerCharacteristic`.
-/
TheoremDoc GraphTheoryGame.bridge_preserves_euler as "bridge_preserves_euler" in "GraphTheory"

/--
MEDIUM
-/
Statement bridge_preserves_euler
  (G : ConnectedGraph)
  (e : Edge)
  (h : e ∉ G.E) :
  eulerCharacteristic (addBridge G e)
    =
  eulerCharacteristic G := by
  rw [eulerCharacteristic]
  rw [vertexCount_addBridge h]
  rw [edgeCount_addBridge h]
  rw [faceCount_addBridge h]
  rw [neg_dist, add_x_sub, eulerCharacteristic]

NewTheorem
  GraphTheoryGame.vertexCount_addBridge
  GraphTheoryGame.edgeCount_addBridge
  GraphTheoryGame.faceCount_addBridge
  GraphTheoryGame.add_x_sub
  GraphTheoryGame.neg_dist
NewDefinition Game.Common.GraphDefs.edgeCount Game.Common.GraphDefs.vertexCount

Conclusion "
## Fri 15:41
### Codeforces Contest Logs

#### Aarjav:

Successful hack

Successful hack

Successful hack

AC - solution flagged for AI usage

Hacked another contestant

#### Vasu:

TLE

TLE

TLE

TLE

WA
"

end GraphTheoryGame
