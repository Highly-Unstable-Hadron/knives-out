import Game.Common.GraphDefs
import Mathlib

namespace GraphTheoryGame

/--
The set of vertices of odd degree.
Used in Level 4.
-/
-- def OddDegreeVertices (G : Graph) : Finset Nat := G.V.filter (fun v => Odd (degree G v))
-- def EvenDegreeVertices (G : Graph) : Finset Nat := G.V.filter (fun v => Even (degree G v))

-- multiset of degrees of each vertex
def DegreeContributions (G : Graph) := (Multiset.map (degree G) G.V.val)
def OddDegreeContributions (G : Graph) := (DegreeContributions G).filter (fun x => Odd x)
def EvenDegreeContributions (G : Graph) := (DegreeContributions G).filter (fun x => Even x)

-- number of nodes with odd degree
def oddDegreeCount (G : Graph) : Nat := (OddDegreeContributions G).card
-- number of nodes with even degree
def evenDegreeCount (G : Graph) : Nat := (EvenDegreeContributions G).card

-- if the sum of a sequence of numbers is even, the number of odd numbers in the sequence must be even
axiom even_sum_even_odds (A : Multiset Nat) (hA : Even (A.sum)) : Even (A.filter (fun a => Odd a)).card
axiom twice (a : Nat) : a + a = 2 * a

@[simp]
def sumDegrees (G : Graph) : Nat := (DegreeContributions G).sum

@[simp] theorem edgeCount_empty :
    edgeCount emptyGraph = 0 := by
  simp [edgeCount, emptyGraph]

@[simp] theorem sumDegrees_empty :
    sumDegrees emptyGraph = 0 := by
  simp [sumDegrees, emptyGraph]
/-
  --------------------------------------------------
  Degree-change lemmas
  --------------------------------------------------
-/

/--
Adding an edge increases the degree of its left endpoint by 1.
-/
axiom degree_addEdge_left
  (G : Graph)
  (e : Edge)
  (h : e ∉ G.E) :
  degree (addEdge G e) e.fst
    =
  degree G e.fst + 1

/--
Adding an edge increases the degree of its right endpoint by 1.
-/
axiom degree_addEdge_right
  (G : Graph)
  (e : Edge)
  (h : e ∉ G.E) :
  degree (addEdge G e) e.snd
    =
  degree G e.snd + 1

/--
All other degrees remain unchanged.
-/
axiom degree_addEdge_other
  (G : Graph)
  (e : Edge)
  (v : Nat)
  (hv₁ : v ≠ e.fst)
  (hv₂ : v ≠ e.snd)
  (h : e ∉ G.E) :
  degree (addEdge G e) v
    =
  degree G v

/-
  --------------------------------------------------
  Counting lemma
  --------------------------------------------------
-/

/--
Adding one new edge increases the total degree sum by 2.
-/
axiom sumDegrees_addEdge
  (G : Graph) (e : Edge) (h : e ∉ G.E) : sumDegrees (addEdge G e)  = sumDegrees G + 2

/-
  --------------------------------------------------
  Graph induction
  --------------------------------------------------
-/

/--
Induction on the number of edges.

This is the induction principle students use
for the Handshake Lemma.
-/
axiom graph_induction
  (P : Graph → Prop)
  (G : Graph)
  (h0 : P emptyGraph)
  (hstep :
    ∀ G e,
      e ∉ G.E →
      P G →
      P (addEdge G e))
  :
  P G

@[simp]
axiom edgeCount_addEdge
  (G : Graph)
  (e : Edge)
  (h : e ∉ G.E) :
  edgeCount (addEdge G e)
    =
  edgeCount G + 1

end GraphTheoryGame
