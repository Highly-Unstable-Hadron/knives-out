import Game.Metadata
import Game.Levels.NumberTheory.L02_Symmetry

World "NumberTheory"

Level 3

Title "Transitivity"

namespace NumberTheory

Introduction "
The final basic property of congruence is transitivity.

Suppose

- `a ≡ b [MOD m]`, and
- `b ≡ c [MOD m]`.

Since all three numbers have the same remainder when divided by `m`,
it follows that

`a ≡ c [MOD m]`.
"

TheoremDoc NumberTheory.congr_trans as "congr_trans" in "NumberTheory"

/--
EASY
-/
Statement congr_trans
  (a b c m : Nat)
  (h1 : Congruent a b m)
  (h2 : Congruent b c m) :
  Congruent a c m := by
    rw [Congruent] at h1 h2
    rw [h2] at h1
    rw [Congruent, h1]

Conclusion "
## Tue 09:31
### GitHub Pull Request no. 314

Archimedes: Formalize Euclidean Geometry.

Review by NSL: Please rewrite in coordinate geometry.

Archimedes: Don't corrupt my circles with your algebra.

NSL: Nobody wants to touch your circles.

Security camera footage (09:42): Archimedes angrily exits the hotel spa naked carrying only a compass.
"

end NumberTheory
