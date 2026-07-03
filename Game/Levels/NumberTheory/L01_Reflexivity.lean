import Game.Metadata

World "NumberTheory"

Level 1

Title "Congruence Modulo m"

namespace NumberTheory

Introduction "
In modular arithmetic, two natural numbers are said to be **congruent modulo m** if they have the
same remainder when divided by `m`.

For example,

- `17 ≡ 5 [MOD 4]`, because both leave remainder `1`.
- `13 ≡ 1 [MOD 6]`, because both leave remainder `1`.

In this world, congruence is represented by the predicate `Congruent`.

Your first task is simply to prove that every number is congruent to itself.
"

/--
```
def Congruent (a b m : Nat) : Prop :=
  a % m = b % m
```

Two natural numbers are **congruent modulo** `m` if they have the same remainder when divided by `m`.

You can unfold this definition with

```
rw [Congruent]
```
-/
DefinitionDoc Game.Common.NTDefs.Congruent as "Congruent" in "NumberTheory"

TheoremDoc NumberTheory.congr_rfl as "congr_rfl" in "NumberTheory"

/--
EASY
-/
Statement congr_rfl
  (a m : Nat) :
  Congruent a a m := by
    rw [Congruent]

NewDefinition Game.Common.NTDefs.Congruent
NewTactic rw nth_rewrite change «repeat»

Conclusion "
## Mon 11:47
### Codeforces

__Terence Tao__

Rating: 3872 → 3719 (-153)

Reason: Hacked by Aarjav

Comments

Aarjav: skill issue

Tao: Reported for AI-generated hacks.

Moderator: Rejected.

Unfortunately, the hack was correct.
"

end NumberTheory
