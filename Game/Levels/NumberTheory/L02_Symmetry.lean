import Game.Metadata
import Game.Levels.NumberTheory.L01_Reflexivity

World "NumberTheory"

Level 2

Title "Symmetry"

namespace NumberTheory

Introduction "
Congruence behaves very much like ordinary equality.

One important property of equality is **symmetry**:

if `a = b`, then `b = a`.

Prove that congruence satisfies the same property.
"

TheoremDoc NumberTheory.congr_symm as "congr_symm" in "NumberTheory"

/--
EASY
-/
Statement congr_symm
  (a b m : Nat)
  (h : Congruent a b m) :
  Congruent b a m := by
    rw [Congruent]
    rw [Congruent] at h
    rw [h]

Conclusion "
## Mon 16:25
### Diary
Sahoo has now spent twelve consecutive hours attempting to prove
2 + 2 = 4
in Lean.
He has refused assistance from everyone.

NSL has instead printed a T-shirt featuring a photograph of Sahoo staring at the error
tactic 'rw' failed and distributed it to the entire conference. It's hilarious.

Curiously, after lunch, they stopped speaking entirely."

end NumberTheory
