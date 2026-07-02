import Game.Metadata
import Game.Levels.GraphTheory.L03_Handshake

World "GraphTheory"

Level 4

Title "Sum of Degrees in a Graph is Even"

namespace GraphTheoryGame

Introduction "
Prove that the sum of the degrees of the vertices in a graph is even. Use `rw [Even]` to expand its definition.

...deja vu
"

/--
`Even a` is literally `∃ k, k + k = a` (there exists some natural number `x` such that `x + x = a`).

Use `rw [Even]` to expand it to this definition.
-/
DefinitionDoc Mathlib.Algebra.Group.Even as "Even" in "Misc"
/--
```
-- multiset of degrees of each vertex
def DegreeContributions (G : ConnectedGraph) := (Multiset.map (degree G) G.V.val)
```
`DegreeContributions G` returns a multiset (a set with possibly repeated elements) containing
the degrees of each vertex of the graph `G`, i.e. `{ ∀ v ∈ G.V, degree v }`
-/
DefinitionDoc Game.Common.GraphDefs.DegreeContributions as "DegreeContributions" in "GraphTheory"
/--
```
axiom twice (a : Nat) : a + a = 2 * a
```
Makes life easier
-/
TheoremDoc GraphTheoryGame.twice as "twice" in "GraphTheory"
/--
The sum of the degrees of all the vertices in a graph is even.
-/
TheoremDoc GraphTheoryGame.even_degree_sum as "even_degree_sum" in "GraphTheory"

Statement even_degree_sum (G : ConnectedGraph) :
  Even (DegreeContributions G).sum := by
  rw [← sumDegrees, Even]
  use edgeCount G
  rw [twice]
  exact handshake_lemma G

NewDefinition Mathlib.Algebra.Group.Even Game.Common.GraphDefs.DegreeContributions
NewTactic use
NewTheorem GraphTheoryGame.twice

end GraphTheoryGame
