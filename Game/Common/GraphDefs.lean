import Mathlib

namespace GraphTheoryGame

structure Edge where
  fst : Nat
  snd : Nat
  hne : fst ≠ snd
deriving DecidableEq

structure Graph where
  V : Finset Nat
  E : Finset Edge

@[simp]
def incident (v : Nat) (e : Edge) : Prop :=
  e.fst = v ∨ e.snd = v

instance (v : Nat) : DecidablePred (incident v) := by
  intro e
  unfold incident
  infer_instance

@[simp]
def degree (G : Graph) (v : Nat) : Nat :=
  (G.E.filter (fun e => incident v e)).card

@[simp]
def edgeCount (G : Graph) : Nat :=
  G.E.card

def emptyGraph : Graph :=
{
  V := ∅,
  E := ∅
}

def isolatedGraph (n: Nat) : Graph :=
{
  V := Finset.Icc 1 n,
  E := ∅
}

def addEdge (G : Graph) (e : Edge) : Graph :=
{
  V := G.V,
  E := insert e G.E
}

end GraphTheoryGame
