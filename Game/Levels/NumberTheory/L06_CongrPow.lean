import Game.Metadata
import Game.Levels.NumberTheory.L05_Multiplication

World "NumberTheory"

Level 6

Title "Congruence and Powers"

namespace NumberTheory

Introduction "
We have seen that congruence is preserved by both addition and multiplication.

What about powers?

If
`a ≡ b [MOD m]`,
is it also true that
`aⁿ ≡ bⁿ [MOD m]`?

Check out your new tactics!
"

/--
```

axiom pow_succ (a : Nat) :
a ^ (n + 1) = a ^ n * a

```

Rewrites a power with exponent `n + 1` as a product.

For example,

```

x^5 = x^4 * x

```

This theorem is especially useful when proving statements about powers by
induction.
-/
TheoremDoc NumberTheory.pow_succ as "pow_succ" in "NumberTheory"
/--
If `a ≡ b mod m`, then `(a ^ n) ≡ (b ^ n) mod m` for all `n`.
-/
TheoremDoc NumberTheory.congr_pow as "congr_pow" in "NumberTheory"

/--
MEDIUM
-/
Statement congr_pow
  (a b m : Nat)
  (n : Nat)
  (h : a % m = b % m) :
  (a ^ n) % m = (b ^ n) % m := by
  induction n with
   | zero =>
      simp
   | succ n ih =>
      rw [pow_succ a, pow_succ b, mod_mul (a^n), mod_mul (b^n), ih, h]
  -- (a b m : Nat)
  -- (n : Nat)
  -- (h : Congruent a b m) :
  -- Congruent (a ^ n) (b ^ n) m := by
  --   rw [Congruent] at h
  --   rw [Congruent]
  --   induction n with
  --   | zero =>
  --       simp
  --   | succ n ih =>
  --       rw [pow_succ a, pow_succ b]
  --       rw [mod_mul (a ^ n) a m, mod_mul (b ^ n) b m]
  --       rw [ih, h]

NewTheorem NumberTheory.pow_succ
NewTactic induction

Conclusion "
## Tue 19:14
### Diary

Someone entered my office.

Nothing was stolen.

Nothing was damaged.

My copy of Concrete Mathematics had simply been rotated exactly ninety degrees.
This is either an exceptionally committed prank,
or someone is trying to find out how closely I pay attention.
"

end NumberTheory
