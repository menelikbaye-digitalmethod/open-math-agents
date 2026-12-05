import Mathlib

/-!
# Tied minima on the codimension-one skeleton of the normal fan

Carles Checa and Ioannis Z. Emiris, *Mixed subdivisions suitable for the
greedy Canny–Emiris formula*, Proposition 2.
https://arxiv.org/abs/2202.12034

For a lattice polytope Δ = conv(A), a linear functional has multiple minimizers
exactly on the codimension-one skeleton of the normal fan. The skeleton is
represented as the union of the normal cones to the positive-dimensional
faces, whose cones have dimension at most n - 1.
-/

namespace OMA.S_arxiv_2202_12034

abbrev Point (n : ℕ) := Fin n → ℝ

def MinNormalCone {n : ℕ} (Δ F : Set (Point n)) : Set (Point n) :=
  {x | ∀ a ∈ F, ∀ b ∈ Δ, dotProduct a x ≤ dotProduct b x}

def LatticeHull {n : ℕ} (A : Finset (Fin n → ℤ)) : Set (Point n) :=
  convexHull ℝ ((fun a : Fin n → ℤ => fun i => (a i : ℝ)) '' (A : Set (Fin n → ℤ)))

theorem main : ∀ {n : ℕ} (A : Finset (Fin n → ℤ)) (_hA : A.Nonempty) (x : Point n),
    let Δ := LatticeHull A
    (∃ a ∈ Δ, ∃ b ∈ Δ, a ≠ b ∧
      ∀ c ∈ Δ, dotProduct a x ≤ dotProduct c x ∧ dotProduct b x ≤ dotProduct c x) ↔
    ∃ F : Set (Point n), IsExposed ℝ Δ F ∧ ¬ F.Subsingleton ∧
      x ∈ MinNormalCone Δ F := by
  sorry

end OMA.S_arxiv_2202_12034
