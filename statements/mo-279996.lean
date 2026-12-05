import Mathlib

/-!
# A quadratic-time test for bilinear feasibility on two simplices

Source: https://mathoverflow.net/questions/279996
Credit: @marcusbuffett

Take the two polyhedra in the constraints to be standard simplices. The cost vectors and the entire interaction matrix are arbitrary. The right side requires at most m times n comparisons, each involving just one entry of the input matrix.
-/

namespace OMA.S_mo_279996

def simplex {n : ℕ} (x : Fin n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def cost {m n : ℕ} (c : Fin m → ℝ) (d : Fin n → ℝ) (E : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ i, c i * x i) + (∑ j, d j * y j) + ∑ i, ∑ j, x i * E i j * y j

theorem main : ∀ (m n : ℕ) (c : Fin m → ℝ) (d : Fin n → ℝ)
    (E : Matrix (Fin m) (Fin n) ℝ) (t : ℝ),
    (∃ x y, simplex x ∧ simplex y ∧ cost c d E x y ≤ t) ↔
    ∃ i j, c i + d j + E i j ≤ t := by sorry

end OMA.S_mo_279996
