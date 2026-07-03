import Game.Metadata
import Game.Levels.GraphTheory.L06_Handshake

World "GraphTheory"

Level 7

Title "Euler's Formula"

namespace GraphTheoryGame

Introduction "
Congratulations! Everything is now in place to prove one of the oldest and most beautiful theorems in graph theory.

For every connected planar graph,

χ = V − E + F = 2,

where

• `V` is the number of vertices,

• `E` is the number of edges,

• `F` is the number of faces.

This remarkable identity was first discovered by Leonhard Euler in the 18th century and is one of the
cornerstones of graph theory and topology.
"

/--
Euler's Formula states that every connected planar graph has Euler characteristic `2`.
-/
TheoremDoc GraphTheoryGame.euler_formula as "euler_formula" in "GraphTheory"

/--
HARD
-/
Statement euler_formula
  (G : ConnectedGraph) :
  eulerCharacteristic G = 2 := by
  Hint "Use `induction G using graph_induction`."
  rw [eulerCharacteristic]
  induction G using graph_induction with
  | empty =>
    change 1 - 0 + 1 = 2
    simp
  | hBridge G e no ih =>
    rw [vertexCount_addBridge no, edgeCount_addBridge no, faceCount_addBridge no]
    rw [← ih]
    simp
    -- exact no
  | hSplit G e no ih =>
    rw [vertexCount_splitFace no, edgeCount_splitFace no, faceCount_splitFace no]
    rw [← ih, neg_dist, ← Nat.add_assoc, sub_x_add]
    -- exact no

-- NewTheorem
--   GraphTheoryGame.eulerCharacteristic
--   GraphTheoryGame.vertexCount_addBridge
--   GraphTheoryGame.edgeCount_addBridge
--   GraphTheoryGame.faceCount_addBridge
--   GraphTheoryGame.vertexCount_splitFace
--   GraphTheoryGame.edgeCount_splitFace
--   GraphTheoryGame.faceCount_splitFace
--   GraphTheoryGame.graph_induction
--   GraphTheoryGame.neg_dist
--   GraphTheoryGame.

Conclusion "
## Tue 18:37
### Recovered Laboratory Report
Mercury concentration in Tao's mouthwash indicates contamination occurred at least 48 hours earlier.
The poison was administered long before symptoms appeared.

## Mon 10:27
### Tao's Diary, Recovered by NSL

I kept searching for who hated me.
Wrong question.
The correct question is:
Who hated what I had become?
"

end GraphTheoryGame
