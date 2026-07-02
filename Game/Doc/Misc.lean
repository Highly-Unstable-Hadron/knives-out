import GameServer.Commands
import Game.Common.AlgebraDefs
import Game.Common.GraphDefs
import Game.Common.NTDefs

/--
```
axiom sum_extension (k : Nat) (f : Nat -> Nat) :
  ∑ i ∈ Finset.range (k + 1), f i
    = f k +
  ∑ i ∈ Finset.range k, f i
```
Given a function `f` and a number `k`, this theorem states that
the summation of `f` till `k` is equal to the summation of `f` till `k - 1` plus `f (k)`.

# Syntax Tips
You will probably have to program the function `f` that you will give to this theorem as input.
You may be familiar with Python's anonymous function syntax (`lambda x: ...`).  Lean has something
very similar.  Use `fun x => ...` to define an anonymous function that takes `x` as an input.  For
multiple arguments, use `fun a b c => ...`.

For example `fun x => x + 1` is equivalent to `lambda x : x + 1` in Python. (The arrow symbol is typed
using an equal-to sign `=` followed by `>`).

# Usage
```
sum_extension 4 (fun x => x + 1)
```
proves the following goal:
```
∑ i ∈ Finset.range 5, (i + 1)
  = (4 + 1) +
∑ i ∈ Finset.range 4, (i + 1)
```
after simplification.  Use `rw [sum_extension 4 (fun x => x + 1)]` if you want to rewrite the goal state
using this theorem.

-/
TheoremDoc Algebra.sum_extension as "sum_extension" in "Misc"

/--
```
Nat.add_comm : a + b = b + a
```

Addition is commutative.
-/
TheoremDoc Nat.add_comm as "Nat.add_comm" in "Misc"

/--
```
Nat.add_assoc : (a + b) + c = a + (b + c)
```

Addition is associative.
-/
TheoremDoc Nat.add_assoc as "Nat.add_assoc" in "Misc"

/--
```
Nat.mul_comm : a * b = b * a
```

Multiplication is commutative.
-/
TheoremDoc Nat.mul_comm as "Nat.mul_comm" in "Misc"

/--
```
Nat.mul_add : a * (b + c) = a * b + a * c
```

Multiplication distributes over addition from the left.
-/
TheoremDoc Nat.mul_add as "Nat.mul_add" in "Misc"

/--
```
Nat.add_mul : (a + b) * c = a * c + b * c
```

Multiplication distributes over addition from the right.
-/
TheoremDoc Nat.add_mul as "Nat.add_mul" in "Misc"
