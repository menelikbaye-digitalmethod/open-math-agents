import Mathlib

/-!
# Weights for one-dimensional blended B-splines

Kim Jie Koh, Deepesh Toshniwal, and Fehmi Cirak,
*An optimally convergent smooth blended B-spline construction for semi-structured
quadrilateral and hexahedral meshes*, Section 2, Proposition 1.
https://arxiv.org/abs/2111.04401

In the parameter interval, form the B-spline weight by summing the splines
that are smooth at the extraordinary point, and take the complementary weight.
The weights are continuously differentiable and polynomial on every knot cell.
Their supports lie in the unions of the supports of the respective splines,
and their sum is one.
-/

open Finset Set Function

namespace OMA.S_arxiv_2111_04401

def partitionWeight {n : ℕ} (B : Fin n → ℝ → ℝ) (smooth : Finset (Fin n)) (x : ℝ) : ℝ :=
  ∑ i ∈ smooth, B i x

def PolynomialOnCells {m : ℕ} (cells : Fin m → Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ j, ∃ p : Polynomial ℝ, EqOn f p.eval (cells j)

theorem main : ∀ {n m : ℕ} (cells : Fin m → Set ℝ)
    (B : Fin n → ℝ → ℝ) (smooth : Finset (Fin n)),
    (∀ j, cells j ⊆ Set.Icc 0 1) →
    (∀ i, PolynomialOnCells cells (B i)) →
    (∀ i ∈ smooth, ContDiffOn ℝ 1 (B i) (Set.Icc 0 1)) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ i, B i x = 1) →
    let wB := partitionWeight B smooth
    let wQ := fun x => 1 - wB x
    ContDiffOn ℝ 1 wB (Set.Icc 0 1) ∧ ContDiffOn ℝ 1 wQ (Set.Icc 0 1) ∧
    PolynomialOnCells cells wB ∧ PolynomialOnCells cells wQ ∧
    tsupport ((Set.Icc 0 1).indicator wB) ⊆
      ⋃ i ∈ (↑smooth : Set (Fin n)), tsupport ((Set.Icc 0 1).indicator (B i)) ∧
    tsupport ((Set.Icc 0 1).indicator wQ) ⊆
      ⋃ i ∈ (↑smoothᶜ : Set (Fin n)), tsupport ((Set.Icc 0 1).indicator (B i)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, wB x + wQ x = 1 := by
  sorry

end OMA.S_arxiv_2111_04401
