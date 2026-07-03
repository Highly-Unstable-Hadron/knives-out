import Game.Metadata
import Game.Levels.NumberTheory.L06_CongrPow

World "NumberTheory"

Level 8

Title "P(a) ≡ P(b) mod m if a ≡ b mod m"

namespace NumberTheory

Introduction "
Prove that for a polynomial `P` of degree `n`, P(a) ≡ P(b) mod m if a ≡ b mod m.

For this problem, you will have to prove this only for the following polynomial:
```
def Polynomial (n x : Nat) :=
  ∑ i ∈ Finset.range (n + 1), x^(i)
```
Given a degree `n` and an input `x`, this computes the polynomial `x^n + x^(n-1) + .. + x^0`.
The coefficients of each term is just `1`.

There are two possible proofs for this level, one with induction and one without. Check out your theorems
and see what feels easier.

This should be useful practise for the summations we will deal with in Algebra World. Check out the
`simp_rw` tacic.
"

/--
Simply an extension of `mod_add` to summations.

We know that if `a ≡ b mod m` and `c ≡ d mod m`, then `a + c ≡ b + d mod m` from `mod_add`.
We express a more general version of `mod_add` in the following way:
```
axiom mod_sum (f : Nat -> Nat) (m n : Nat) :
   (∑ i ∈ Finset.range (n+1), f i) % m = (∑ i ∈ Finset.range (n+1), (f i % m)) % m
```

The `∑ i ∈ Finset.range (n+1),` part can be read as "summation for all `i` from 0 to `n`".

`f` is a function that takes a natural number (`i` in this case) and returns a natural number
(it's the most general way to express a sequence we could come up with).

You probably will not have to provide `f` as an argument.  Try `rw [mod_sum]` if you something
similar to this in your goal state. If the compiler asks you to provide a function `f`, in that case
you can create anonymous functions in Lean with the syntax `(fun i => ...)` (identical to Python's
`(lambda i : ..)` that you may be familiar with).  The `=>` sign is written by an equal-to sign (=)
followed immediately by a greater-than sign (>).
-/
TheoremDoc NumberTheory.mod_sum as "mod_sum" in "NumberTheory"
/--
```
def Polynomial (n x : Nat) :=
  ∑ i ∈ Finset.range (n + 1), x^(i)
```

Given a degree `n` and an input `x`, this computes the polynomial `x^n + x^(n-1) + .. + x^0`.
-/
DefinitionDoc Game.Common.NTDefs.Polynomial as "Polynomial" in "NumberTheory"

axiom sum_extension (k : Nat) (f : Nat -> Nat) :
  ∑ i ∈ Finset.range (k + 1), f i
    = f k +
  ∑ i ∈ Finset.range k, f i

/--
HARD
-/
Statement
  (a b m n : Nat)
  (h : Congruent a b m) :
  Congruent
    (Polynomial n a)
    (Polynomial n b)
    m := by
  rw [Congruent]
  repeat rw [Polynomial]
  rw [mod_sum]
  nth_rewrite 2 [mod_sum]
  have ha (n : Nat) := congr_pow a b m n h
  simp_rw [ha]

  -- rw [Congruent] at *
  -- repeat rw [Polynomial]
  -- induction n with
  -- | zero =>
  --   change a^0 % m = b ^ 0 % m
  --   change 1 % m = 1 % m
  --   rfl
  -- | succ n hn =>
  --   rw [sum_extension, mod_add]
  --   nth_rewrite 2 [sum_extension, mod_add]
  --   rw [congr_pow a b m (n + 1) h, hn]

NewTheorem NumberTheory.mod_sum Algebra.sum_extension
NewDefinition Game.Common.NTDefs.Polynomial
NewTactic simp_rw «have»

Conclusion "
## Wed 08:55
### eBay Purchase History

__Purchased:__
1. Antique brass compass
2. Industrial-strength mouthwash
3. Lock-picking handbook
4. 48 whiteboard markers

The mouthwash seller deleted their account twenty minutes later.
"

end NumberTheory
