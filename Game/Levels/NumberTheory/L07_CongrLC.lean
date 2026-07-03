import Game.Metadata

World "NumberTheory"

Level 7

Title "Congruence of Linear Combinations"

namespace NumberTheory

Introduction "
Given two numbers `a` and `b`, a linear combination of `a` and `b` is defined as `x*a + y*b` for some
`x` and `y`.

For example, `2*a + 5*b`, `a + b`, etc are linear combinations of `a` and `b`.

Prove that if `a ≡ b [MOD m]`, then all linear combinations of `a` and `b` are congruent to each other.
"

/--

Given two numbers `a` and `b`, a linear combination of `a` and `b` is defined as `x*a + y*b` for some
`x` and `y`.

For example, `2*a + 5*b`, `a + b`, etc are linear combinations of `a` and `b`.

`congr_LC` states that `a ≡ b [MOD m]`, then all linear combinations of `a` and `b` are congruent
to each other.
-/
TheoremDoc NumberTheory.congr_LC as "congr_LC" in "NumberTheory"

Statement congr_LC
  (a b m x y x1 y1 : Nat)
  (h : Congruent a b m) :
  Congruent
    (x * a + y * b)
    (x * a + y * b)
    m := by
  rw [Congruent] at *
  rw [mod_add]
  nth_rewrite 2 [mod_add]
  rw [mod_mul]
  nth_rewrite 2 [mod_mul]
  nth_rewrite 3 [mod_mul]
  nth_rewrite 4 [mod_mul]
  rw [h]

end NumberTheory
