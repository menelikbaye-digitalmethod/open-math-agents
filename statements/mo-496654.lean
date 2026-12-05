import Mathlib

open Polynomial

namespace OMA.S_mo_496654

abbrev Adj := Matrix (Fin 5) (Fin 5) ℤ

def complete : Adj :=
  !![0,1,1,1,1; 1,0,1,1,1; 1,1,0,1,1; 1,1,1,0,1; 1,1,1,1,0]

def bipartite : Adj :=
  !![0,0,1,1,1; 0,0,1,1,1; 1,1,0,0,0; 1,1,0,0,0; 1,1,0,0,0]

def star : Adj :=
  !![0,0,1,1,1; 0,0,0,0,0; 1,0,0,0,0; 1,0,0,0,0; 1,0,0,0,0]

def hasWalks (A : Adj) : Prop := ∀ k : ℕ, ∃ i j, 0 < (A^k) i j

def directedPath (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

theorem main :
    (∀ i j, 0 ≤ star i j ∧ star i j ≤ bipartite i j ∧ bipartite i j ≤ complete i j) ∧
    complete.charpoly = (X - 4) * (X + 1)^4 ∧
    bipartite.charpoly = (X^2 - 6) * X^3 ∧
    star.charpoly = (X^2 - 3) * X^3 ∧
    (0 : Adj).charpoly = X^5 ∧
    hasWalks complete ∧ hasWalks bipartite ∧ hasWalks star ∧
    (∀ n : ℕ, (directedPath n).charpoly = X^(n+1) ∧
      ∀ i : Fin n, directedPath n i.castSucc i.succ = 1) := by
  sorry

end OMA.S_mo_496654
