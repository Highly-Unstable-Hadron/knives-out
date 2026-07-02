import Game.Metadata

World "GraphTheory"

Level 3

Title "Euler Characteristic"

namespace GraphTheoryGame

Introduction "
The famous Euler characteristic of a connected planar graph is defined as

χ = V - E + F

where

• V is the number of vertices,
• E is the number of edges,
• F is the number of faces.

Euler's Formula states that every connected planar graph satisfies

χ = 2.

Rather than proving this immediately, we'll first define the Euler characteristic and compute it for the
simplest connected graph possible: a single isolated vertex.

The next few levels will show that the Euler characteristic never changes when we build larger graphs,
which will make Euler's Formula almost immediate.
"

/--
```
def eulerCharacteristic (G : ConnectedGraph) : Nat :=
  vertexCount G - edgeCount G + G.faceCount
```

The **Euler characteristic** of a connected planar graph.

For a graph with

* `V` vertices,
* `E` edges,
* `F` faces,

it is defined as

χ = V − E + F.
-/
DefinitionDoc Game.Common.GraphDefs.eulerCharacteristic as "eulerCharacteristic" in "GraphTheory"

/--
The Euler characteristic of an empty graph is 2.  See `emptyGraph` for more.
-/
TheoremDoc GraphTheoryGame.eulerCharacteristic_empty as "eulerCharacteristic_empty" in "GraphTheory"
/--
```
def emptyGraph : ConnectedGraph :=
{
  V := {1},
  E := ∅,
  faceCount := 1
}
```
An empty graph with a single vertex and no edges.
-/
DefinitionDoc Game.Common.GraphDefs.emptyGraph as "emptyGraph" in "GraphTheory"

Statement eulerCharacteristic_empty :
  eulerCharacteristic emptyGraph = 2 := by
  rw [eulerCharacteristic]
  change 1 - 0 + 1 = 2
  simp

NewDefinition Game.Common.GraphDefs.eulerCharacteristic Game.Common.GraphDefs.emptyGraph

end GraphTheoryGame
