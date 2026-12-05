import Mathlib

/-! # Optimal transport between two matrices
Source: https://mathoverflow.net/questions/453086 -/

namespace OMA.S_mo_453086

abbrev Heatmap (R C : Type*) [Fintype R] [Fintype C] :=
  {M : Matrix R C ℝ // (∀ i j, 0 ≤ M i j) ∧ (∑ x : R × C, M x.1 x.2) = 1}

abbrev Plan (X : Type*) := X → X → ℝ

def Couples {X : Type*} [Fintype X] (a b : X → ℝ) (p : Plan X) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ (∀ x, (∑ y, p x y) = a x) ∧ (∀ y, (∑ x, p x y) = b y)

def Cost {X : Type*} [Fintype X] [MetricSpace X] (p : Plan X) : ℝ :=
  ∑ x, ∑ y, p x y * dist x y

def mass {R C : Type*} [Fintype R] [Fintype C] (M : Heatmap R C) (x : R × C) : ℝ :=
  M.val x.1 x.2

/-- For any ground metric on the grid, minimizing the stated finite linear
objective over nonnegative couplings with the two heatmaps as marginals
attains a minimum and gives a metric on normalized heatmaps. -/
theorem main : ∀ (R C : Type) [Fintype R] [Fintype C] [MetricSpace (R × C)],
    ∃ D : Heatmap R C → Heatmap R C → ℝ,
      (∀ M N, ∃ p : Plan (R × C), Couples (mass M) (mass N) p ∧ D M N = Cost p ∧
        ∀ q : Plan (R × C), Couples (mass M) (mass N) q → Cost p ≤ Cost q) ∧
      (∀ M N, 0 ≤ D M N) ∧
      (∀ M N, D M N = 0 ↔ M = N) ∧
      (∀ M N, D M N = D N M) ∧
      (∀ L M N, D L N ≤ D L M + D M N) := by sorry

end OMA.S_mo_453086
