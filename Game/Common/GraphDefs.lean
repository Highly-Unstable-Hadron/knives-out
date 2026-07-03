import Mathlib
namespace GraphTheoryGame

structure Edge where
  fst : Nat
  snd : Nat
  hne : fst ≠ snd
deriving DecidableEq

structure ConnectedGraph where
  V : Finset Nat
  E : Finset Edge
  faceCount : Nat

@[simp]
def incident (v : Nat) (e : Edge) : Prop := e.fst = v ∨ e.snd = v
instance (v : Nat) : DecidablePred (incident v) := by
  intro e
  unfold incident
  infer_instance
@[simp]
def degree (G : ConnectedGraph) (v : Nat) : Nat := (G.E.filter (fun e => incident v e)).card
@[simp]
def DegreeContributions (G : ConnectedGraph) := (Multiset.map (degree G) G.V.val)
@[simp]
def OddDegreeContributions (G : ConnectedGraph) := (DegreeContributions G).filter (fun x => Odd x)
@[simp]
def EvenDegreeContributions (G : ConnectedGraph) := (DegreeContributions G).filter (fun x => Even x)
@[simp]
def oddDegreeCount (G : ConnectedGraph) : Nat := (OddDegreeContributions G).card
def evenDegreeCount (G : ConnectedGraph) : Nat := (EvenDegreeContributions G).card

def sumDegrees (G : ConnectedGraph) : Nat := (DegreeContributions G).sum
axiom even_sum_even_odds (A : Multiset Nat) (hA : Even (A.sum)) : Even (A.filter (fun a => Odd a)).card

def edgeCount (G : ConnectedGraph) : Nat := G.E.card

def vertexCount (G : ConnectedGraph) : Nat := G.V.card

def emptyGraph : ConnectedGraph :=
{
  V := {1},
  E := ∅,
  faceCount := 1
}

def addBridge (G : ConnectedGraph) (e : Edge) : ConnectedGraph :=
{
  V := insert e.snd G.V
  E := insert e G.E
  faceCount := G.faceCount
}

def splitFace (G : ConnectedGraph) (e : Edge) : ConnectedGraph :=
{
  V := G.V
  E := insert e G.E
  faceCount := G.faceCount + 1
}

axiom sumDegrees_addBridge {G : ConnectedGraph} {e : Edge} (h : e ∉ G.E) : sumDegrees (addBridge G e) = sumDegrees G + 2
axiom sumDegrees_splitFace {G : ConnectedGraph} {e : Edge} (h : e ∉ G.E) : sumDegrees (splitFace G e) = sumDegrees G + 2
axiom edgeCount_addBridge {G : ConnectedGraph} {e : Edge} (h : e ∉ G.E) : edgeCount (addBridge G e) = edgeCount G + 1
axiom edgeCount_splitFace {G : ConnectedGraph} {e : Edge} (h : e ∉ G.E) : edgeCount (splitFace G e) = edgeCount G + 1
axiom vertexCount_addBridge (h : e ∉ G.E) : vertexCount (addBridge G e) = vertexCount G + 1
axiom vertexCount_splitFace (h : e ∉ G.E) : vertexCount (splitFace G e) = vertexCount G
axiom faceCount_addBridge (h : e ∉ G.E) : (addBridge G e).faceCount = G.faceCount
axiom faceCount_splitFace (h : e ∉ G.E) : (splitFace G e).faceCount = G.faceCount + 1

axiom graph_induction
  (P : ConnectedGraph → Prop)
  (G : ConnectedGraph)
  (empty : P emptyGraph)
  (hBridge :
    ∀ G e,
      e ∉ G.E →
      P G →
      P (addBridge G e))
  (hSplit :
    ∀ G e,
      e ∉ G.E →
      P G →
      P (splitFace G e))
  :
  P G

axiom sub_x_add (y a x : Nat) : y - a + x + a = y + x
axiom add_x_sub (y a x : Nat) : y + a - x - a = y - x
axiom neg_dist (a b c : Nat) : a - (b + c) = a - b - c
axiom twice (a : Nat) : a + a = 2*a

def eulerCharacteristic (G : ConnectedGraph) : Nat :=
  vertexCount G - edgeCount G + G.faceCount

end GraphTheoryGame
