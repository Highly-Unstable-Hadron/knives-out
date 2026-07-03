import Game.Metadata
import Game.Levels.AlgebraWorld.L02_ChooseNN

World "Algebra"

Level 4

Title "Hockey Stick Theorem"

namespace Algebra

Introduction "
The hockey-stick theorem is a famous mathematical rule in combinatorics. It states that the sum of
the numbers along any diagonal in Pascal's triangle, starting from any element on the outer edge,
is equal to the element just below and to the opposite side of the diagonal's end.

More formally,
∑(k = r till k = n) choose k r = choose (n + 1) (r + 1)
"

/--
```
def diagonalSum (n k : Nat) : Nat :=
  ∑ i ∈ Finset.range (k + 1),
    choose (n + i) n
```
Sum of the numbers along any diagonal in Pascal's triangle, starting from any element on the outer
edge. Used in the theorem `hockey_stick`.
-/
DefinitionDoc Game.Common.AlgebraDefs.diagonalSum as "diagonalSum" in "Algebra"

-- axiom choose_nn : choose n n = 1  -- level 2
/--
Hockey-stick theorem: ∑(k = r till k = n) choose k r = choose (n + 1) (r + 1)
-/
Statement
  (n k : Nat) :
  diagonalSum n k
    =
  choose (n + k + 1) (n + 1) := by
  rw [diagonalSum]
  induction k with
  | zero =>
    rw [choose_nn]
    change choose n n = 1
    exact choose_nn n
  | succ k a =>
    rw [sum_extension (k + 1) (fun i => choose (n + i) n), a, pascal_rule (n + (k + 1)) n]
    rfl

NewTheorem Algebra.sum_extension
NewDefinition Game.Common.AlgebraDefs.diagonalSum

Conclusion "
## Thu 10:41
### Discord DMs

Tao:
Your Lean code doesn't compile. Get a better goddess to write your proofs.
Also stop reading proofs off your tongue. It's disgusting.

Ramanujan:
Don't you dare

_Tao is blocked_
"

end Algebra
