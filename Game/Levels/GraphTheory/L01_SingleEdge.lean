import Game.Metadata

World "GraphTheory"

Level 1

Title "One Edge Contributes Two"

namespace GraphTheoryGame

Introduction
"
An edge contributes 1 to the degree of each endpoint.

How much does it contribute in total?

`oneEdgeGraph` is defined as:
```
def oneEdgeGraph : ConnectedGraph :=
{
  V := { 1, 2 },        // vertices
  E := { Edge.mk 1 2 }, // edges
  faceCount := 1        // faces
}
```

It is a graph with 2 vertices (labelled 1 and 2 respectively) and a single edge between them.
"

@[simp]
def oneEdgeGraph : ConnectedGraph :=
{
  V := { 1, 2 },
  E := { (Edge.mk 1 2 (by decide)) },
  faceCount := 1
}

/--
```
def sumDegrees (G : ConnectedGraph) : Nat := (DegreeContributions G).sum
```
The sum of the degrees of all the vertices in the graph. See definition of `degree` for more.
-/
DefinitionDoc Game.Common.GraphDefs.sumDegrees as "sumDegrees" in "GraphTheory"

/--
EASY
-/
Statement : sumDegrees (oneEdgeGraph) = 2 := by
  Hint "Try `change`ing it to something equivalent (...wait doesn't this just say 1 + 1 = 2?)"
  -- rw [sumDegrees]
  -- change degree oneEdgeGraph 1 + degree oneEdgeGraph 2 = 2
  -- repeat rw [degree]
  change 1 + 1 = 2
  simp

Conclusion "That was easy, wasn't it"

NewTactic simp change
NewDefinition Game.Common.GraphDefs.sumDegrees

Conclusion "
## Fri 09:10
### Diary

Vasu and I attempted to group-solve an APIO problem.
The discussion consisted entirely of:

Vasu:
\"Segment tree.\"

Me:
\"Why?\"

Vasu:
\"Segment tree.\"

We solved the problem.

I still don't know why.
"

end GraphTheoryGame
