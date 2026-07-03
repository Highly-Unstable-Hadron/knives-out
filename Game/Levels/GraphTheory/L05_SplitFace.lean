import Game.Metadata
import Game.Levels.GraphTheory.L04_AttachBridge

World "GraphTheory"

Level 5

Title "Splitting a Face"

namespace GraphTheoryGame

Introduction "
The second way to construct a connected planar graph is by **splitting a face**.

Unlike adding a bridge, this operation does **not** introduce a new vertex.

Instead, it

• adds one new edge,
• splits one existing face into two.

Once again, these changes perfectly balance each other, so the Euler characteristic remains unchanged.

This finishes the two local ingredients needed for Euler's Formula.
"

/--
```
axiom vertexCount_splitFace (h : e ∉ G.E) :
  vertexCount (splitFace G e)
    =
  vertexCount G
```

Splitting a face does not change the number of vertices.
-/
TheoremDoc GraphTheoryGame.vertexCount_splitFace as "vertexCount_splitFace" in "GraphTheory"

/--
```
axiom edgeCount_splitFace
  {G : ConnectedGraph}
  {e : Edge}
  (h : e ∉ G.E) :
  edgeCount (splitFace G e)
    =
  edgeCount G + 1
```

Splitting a face introduces exactly one new edge.

## Important:
Doing just `rw [edgeCount_splitFace]` forces you to prove `e ∉ G.E` later as that assumption is an argument
for `edgeCount_splitFace`. If you already have `h : e ∉ G.E` as a hypothesis, you can directly try
`rw [edgeCount_splitFace G e h]`. Providing all the arguments here means you don't have prove
separately `e ∉ G.E` later.
-/
TheoremDoc GraphTheoryGame.edgeCount_splitFace as "edgeCount_splitFace" in "GraphTheory"

/--
```
axiom faceCount_splitFace (h : e ∉ G.E) :
  (splitFace G e).faceCount
    =
  G.faceCount + 1
```

Splitting a face increases the number of faces by one.
-/
TheoremDoc GraphTheoryGame.faceCount_splitFace as "faceCount_splitFace" in "GraphTheory"

/--
```
axiom sub_x_add (y a x : Nat) : y - a + x + a = y + x
```

A helper theorem for simplifying subtraction.
-/
TheoremDoc GraphTheoryGame.sub_x_add as "sub_x_add" in "Misc"
/--
```
def splitFace (G : ConnectedGraph) (e : Edge) : ConnectedGraph :=
{
  V := G.V
  E := insert e G.E
  faceCount := G.faceCount + 1
}
```

Adds an edge that **splits one face into two**.

Unlike `addBridge`, this operation does **not** introduce any new vertices.
Instead, it inserts a new edge into the graph, increasing the number of faces by one.

Intuitively,

```
Before:           After:

+--------+        +--------+
|        |        |\       |
|        |   →    | \      |
|        |        |  \     |
+--------+        +--------+
```

The new edge divides one existing face into two smaller faces.

See also:

* `vertexCount_splitFace`
* `edgeCount_splitFace`
* `faceCount_splitFace`
-/
DefinitionDoc Game.Common.GraphDefs.splitFace as "splitFace" in "GraphTheory"

/--
Splitting a face preserves the Euler characteristic.
-/
TheoremDoc GraphTheoryGame.splitFace_preserves_euler as "splitFace_preserves_euler" in "GraphTheory"

/--
MEDIUM
-/
Statement splitFace_preserves_euler
  (G : ConnectedGraph)
  (e : Edge)
  (h : e ∉ G.E) :
  eulerCharacteristic (splitFace G e)
    =
  eulerCharacteristic G := by
  rw [eulerCharacteristic]
  rw [vertexCount_splitFace h]
  rw [edgeCount_splitFace h]
  rw [faceCount_splitFace h]
  rw [← Nat.add_assoc]
  rw [neg_dist, sub_x_add]
  rw [eulerCharacteristic]

NewTheorem
  GraphTheoryGame.vertexCount_splitFace
  GraphTheoryGame.edgeCount_splitFace
  GraphTheoryGame.faceCount_splitFace
  GraphTheoryGame.sub_x_add
  Nat.add_assoc Nat.add_comm
NewDefinition Game.Common.GraphDefs.splitFace

Conclusion "
## Fri 16:02
### Git History

Moksh: 47 signed commits in 8 hours
Sahoo: 21 signed commits in 4 hours
"


end GraphTheoryGame
