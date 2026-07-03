import GameServer
import GameServer.Commands

/--
_credits: github.com/leanprover-community/NNG4_
# Summary

The `have` tactic can be used to add new hypotheses to a level, but of course
you have to prove them.  Use `have` for hypothesis/propositions and `let` for explicit objects/functions.


## Example

The simplest usage is like this. If you have `a` in your context and you execute

`have ha : a = 0`

then you will get a new goal `a = 0` to prove, and after you've proved
it you will have a new hypothesis `ha : a = 0` in your original goal.

## Example

If you already have a proof of what you want to `have`, you
can just create it immediately. For example, if you have `a` and `b`
number objects, then

`have h2 : succ a = succ b → a = b := succ_inj a b`

will directly add a new hypothesis `h2 : succ a = succ b → a = b`
to the context, because you just supplied the proof of it (`succ_inj a b`).

## Example

If you have a proof to hand, then you don't even need to state what you
are proving. For example

`have h2 := succ_inj a b`

will add `h2 : succ a = succ b → a = b` as a hypothesis.
-/
TacticDoc «have»

/--
`induction` proves a statement for every natural
number by proving:

* a base case
* an inductive step

# Example:

```
theorem : n - 1 + 1 = n := by
  induction n with
  | zero =>
  simp
  | succ n ih =>
  simp [ih]
```

# induction generalizing
Syntax: `induction <x> generalizing <y> with ..`

It's an extension of the `induction` tactic that allows you to induct better on functions with multiple
arguments.

Say you need to prove `f(x, y, z) = g(x)` by induction on `x`. Your induction hypothesis will eventually
become `f(x, y, z) = g(x)` and goal state `f(x + 1, y, z) = g(x + 1)`.  However, what if, in the process of
manipulating/rewriting the function, you get a goal state of say `f(x + 1, 2 * y, √ z) = g(x + 1)`?
You can no longer substitute the induction hypothesis `f(x, y, z) = g(x)` because the variables `y` and `z`
are different.

Fear not!  You just need to change the first line from `induction x with` to
`induction x generalizing y z with`.  This changes your induction hypothesis to
`∀ (y z), f(x, y, z) = g(x)` instead of just `f(x, y, z) = g(x)`.

Now, you can still substitute this hypothesis into your goal state by doing
`rw [induction_hyp (2 * y) (√ z)]` (or whatever your induction hypothesis is named and whatever y
 and z you want).

Remember, you have to give `y` and `z` as arguments in this case before you can use `rw` on it!
-/
TacticDoc induction

/--
Solves any trivial inequalities, like, say `0 < 1` or `k - 1 < k`.
Just type `linarith` to use it.
-/
TacticDoc linarith

/--
Identical to `rw` in usage and syntax, except `rw` doesn't work inside summations while `simp_rw`
does.
```
simp_rw [h1, h2, ← h3]
```
-/
TacticDoc simp_rw


/--
`simp` simplifies the goal using known definitions and theorems.

Example:
```
example : 0 + n = n := by
simp
```

You can also do `simp at h` to simplify at hypothesis `h`.
-/
TacticDoc simp

/--
_credits: github.com/leanprover-community/NNG4_
## Summary

If `h` is a proof of `X = Y`, then `rw [h]` will change
all `X`s in the goal to `Y`s.

### Variants

* `rw [← h]` (changes `Y` to `X`)
* `rw [h] at h2` (changes `X` to `Y` in hypothesis `h2` instead of the goal)
* `rw [h] at *` (changes `X` to `Y` in the goal and all hypotheses)

## Details

The `rw` tactic is a way to do \"substituting in\". There
are two distinct situations where use this tactics.

1) If `h : A = B` is a hypothesis (i.e., a proof of `A = B`)
in your local context (the box in the top right)
and if your goal contains one or more `A`s, then `rw [h]`
will change them all to `B`'s.

2) The `rw` tactic will also work with proofs of theorems
which are equalities (look for them in the drop down
menu on the left, within Theorem Statements).
For example, in world 1 level 4
we learn about `add_zero x : x + 0 = x`, and `rw [add_zero]`
will change `x + 0` into `x` in your goal (or fail with
an error if Lean cannot find `x + 0` in the goal).

Important note: if `h` is not a proof of the form `A = B`
or `A ↔ B` (for example if `h` is a function, an implication,
or perhaps even a proposition itself rather than its proof),
then `rw` is not the tactic you want to use. For example,
`rw (P = Q)` is never correct: `P = Q` is the true-false
statement itself, not the proof.
If `h : P = Q` is its proof, then `rw [h]` will work.

Pro tip 1: If `h : A = B` and you want to change
`B`s to `A`s instead, try `rw [←h]` (get the arrow with `\\l` and
note that this is a small letter L, not a number 1).

### Example:
If it looks like this in the top right hand box:

```
Objects:
  x y : ℕ
Assumptions:
  h : x = y + y
Goal:
  succ (x + 0) = succ (y + y)
```

then

`rw [add_zero]`

will change the goal into `succ x = succ (y + y)`, and then

`rw [h]`

will change the goal into `succ (y + y) = succ (y + y)`, and then completes the proof.

### Example:

You can use `rw` to change a hypothesis as well.
For example, if your local context looks like this:

```
Objects:
  x y : ℕ
Assumptions:
  h1 : x = y + 3
  h2 : 2 * y = x
Goal:
  y = 3
```
then `rw [h1] at h2` will turn `h2` into `h2 : 2 * y = y + 3`.
-/
TacticDoc rw

/--
_credits: github.com/leanprover-community/NNG4_
## Summary

`rfl` proves goals of the form `X = X`.

## Details

The `rfl` tactic will close any goal of the form `A = B`
where `A` and `B` are *exactly the same thing*.

## Example:
If it looks like this in the top right hand box:
```
Objects:
  a b c d : ℕ
Goal:
  (a + b) * (c + d) = (a + b) * (c + d)
```

then `rfl` will close the goal and solve the level.

## Game modifications
`rfl` in this game is weakened.

The real `rfl` could also proof goals of the form `A = B` where the
two sides are not *exactly identical* but merely
*\"definitionally equal\"*. That means the real `rfl`
could prove things like `a + 0 = a`.
-/
TacticDoc rfl

/--
_credits: github.com/leanprover-community/NNG4_
## Summary
If the goal is a statement P, then exact h will close the goal if h is a proof of P.

## Example
If the goal is `x = 37` and you have a hypothesis `h : x = 37` then exact h will solve the goal.

## Example
If the goal is `x + 0 = x` then exact `add_zero x` will close the goal.

## Exact needs to be exactly right
Note that exact add_zero will not work in the previous example; for exact h to work, h has to be
exactly a proof of the goal. add_zero is a proof of `∀ n, n + 0 = n` or, if you like, a proof of
`? + 0 = ?` where ? needs to be supplied by the user. This is in contrast to rw and apply, which will
"guess the inputs" if necessary. If the goal is `x + 0 = x` then `rw [add_zero]` and `rw [add_zero x]`
will both change the goal to `x = x`, because `rw` guesses the input to the function add_zero.
-/
TacticDoc exact

/--
_credits: github.com/leanprover-community/NNG4_
## Summary
If the goal is P → Q, then `intro h` will introduce `h : P` as a hypothesis, and change the goal to
Q. Mathematically, it says that to prove P ⟹ Q, we can assume P and then prove Q.

## Example:
If your goal is `x + 1 = y + 1 → x = y` (the way Lean writes `x+1=y+1⟹x=y`) then `intro h` will
give you a hypothesis `x+1=y+1` named `h`, and the goal will change to `x=y`.
-/
TacticDoc intro

/--
_credits: github.com/leanprover-community/NNG4_
## Summary
If `t : P → Q` is a proof that P⟹Q, and h : P is a proof of P, then apply t at h will change h to a proof of Q. The idea is that if you know P is true, then you can deduce from t that Q is true.

If the goal is Q, then apply t will "argue backwards" and change the goal to P. The idea here is that if you want to prove Q, then by t it suffices to prove P, so you can reduce the goal to proving P.

## Example:
`succ_inj x y` is a proof that `succ x = succ y → x = y`.

So if you have a hypothesis `h : succ (a + 37) = succ (b + 42)` then `apply succ_inj at h`
will change h to `a + 37 = b + 42`. You could write `apply succ_inj (a + 37) (b + 42) at h` but Lean
is smart enough to figure out the inputs to succ_inj.

## Example
If the goal is `a * b = 7`, then `apply succ_inj` will turn the goal into `succ (a * b) = succ 7`.
-/
TacticDoc apply

/--
## change

The change tactic changes a goal to something definitionally equal to it. If the definition of X is Y,
that is, `X := Y`, and the Goal is X, you can write `change Y` and the Goal will change to Y.
You can also do this at a hypothesis; if you have a hypothesis `h : X`, you can write `change Y at h`,
and h will change to `h : Y`.

## Usage

It's especially useful for algebraic simplification.
Say you have a goal state of `a*0 = 0`.  You can do `change 0 = 0`.

Or if you have `a^0 = 1`.  You can do `change 1 = 1`

You can also use it to remove brackets from an expression.  Say you have `a + (b + c) = ...`
Try `change a + b + c = ...`
-/
TacticDoc change
