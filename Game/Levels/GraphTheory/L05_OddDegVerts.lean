import Game.Metadata
import Game.Levels.GraphTheory.L04_EvenDegreeSum

World "GraphTheory"

Level 5

Title "Odd-Degree Vertices Come In Pairs"
namespace GraphTheoryGame

Introduction
"
The Handshake Lemma tells us that the sum of all degrees is even.

Use this fact to show that the number of odd-degree vertices is even.
"

Statement
  (G : Graph) :
  Even (oddDegreeCount G) := by
  Hint "Use the `handshake_lemma` you proved last level"
  have f1 := even_sum_even_odds (DegreeContributions G) even_degree_sum
  rw [oddDegreeCount, OddDegreeContributions]
  exact f1

NewTactic «have» use
/--
`Odd a` is literally `∃ k, 2*k + 1 = a` (there exists some natural number `k` such that `2*k + 1 = a`).

Use `rw [Odd]` to expand it to this definition.
-/
DefinitionDoc Mathlib.Algebra.Group.Odd as "Odd" in "Misc"
/--
```
-- multiset of degrees of each vertex
def DegreeContributions (G : Graph) := (Multiset.map (degree G) G.V.val)
def OddDegreeContributions (G : Graph) := (DegreeContributions G).filter (fun x => Odd x)
-- number of nodes with odd degree
def oddDegreeCount (G : Graph) : Nat := (OddDegreeContributions G).card
```
`oddDegreeCount G` gives you the number of vertices in the graph with odd degree.
-/
DefinitionDoc Game.Common.GraphParity.oddDegreeCount as "oddDegreeCount" in "GraphTheory"
/--
```
-- multiset of degrees of each vertex
def DegreeContributions (G : Graph) := (Multiset.map (degree G) G.V.val)
def EvenDegreeContributions (G : Graph) := (DegreeContributions G).filter (fun x => Even x)
-- number of nodes with even degree
def evenDegreeCount (G : Graph) : Nat := (EvenDegreeContributions G).card
```
`evenDegreeCount G` gives you the number of vertices in the graph with even degree.
-/
DefinitionDoc Game.Common.GraphParity.evenDegreeCount as "evenDegreeCount" in "GraphTheory"
/--
```
-- multiset of degrees of each vertex
def DegreeContributions (G : Graph) := (Multiset.map (degree G) G.V.val)
def EvenDegreeContributions (G : Graph) := (DegreeContributions G).filter (fun x => Even x)
```
`EvenDegreeContributions G` returns a multiset (a set with possibly repeated elements) containing
the degrees of the vertices in the graph `G` whose degree is even, i.e. `{ ∀ v ∈ G.V, (degree v) if Even (degree v) }`
-/
DefinitionDoc Game.Common.GraphParity.EvenDegreeContributions as "EvenDegreeContributions" in "GraphTheory"
/--
```
-- multiset of degrees of each vertex
def DegreeContributions (G : Graph) := (Multiset.map (degree G) G.V.val)
def OddDegreeContributions (G : Graph) := (DegreeContributions G).filter (fun x => Odd x)
```
`OddDegreeContributions G` returns a multiset (a set with possibly repeated elements) containing
the degrees of the vertices in the graph `G` whose degree is odd, i.e. `{ ∀ v ∈ G.V, (degree v) if Odd (degree v) }`
-/
DefinitionDoc Game.Common.GraphParity.OddDegreeContributions as "OddDegreeContributions" in "GraphTheory"
/--
```
-- if the sum of a sequence of numbers is even, the number of odd numbers in the sequence must be even
axiom even_sum_even_odds (A : Multiset Nat) (hA : Even (A.sum)) : Even (A.filter (fun a => Odd a)).card
```
`even_sum_even_odds A hA` is the proof that the total number of odd numbers in `A` must be even if
`∑ (a ∈ A)` is even.  The hypothesis that the sum of the elements of `A` is even is `hA`.
-/
TheoremDoc GraphTheoryGame.even_sum_even_odds as "even_sum_even_odds" in "Misc"

NewDefinition Mathlib.Algebra.Group.Odd Game.Common.GraphParity.oddDegreeCount Game.Common.GraphParity.evenDegreeCount
  Game.Common.GraphParity.OddDegreeContributions Game.Common.GraphParity.EvenDegreeContributions
NewTheorem GraphTheoryGame.even_sum_even_odds

end GraphTheoryGame
