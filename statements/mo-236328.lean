import Mathlib
/-! # Average nastiness of a Newton polytope
https://mathoverflow.net/questions/236328
-/
namespace OMA.S_mo_236328
open MeasureTheory
abbrev Sphere (n : ℕ) := {x : Fin n → ℝ // ∑ i, x i ^ 2 = 1}
def exponent {n d : ℕ} (w : Fin d → Fin n) (i : Fin n) : ℝ := (Finset.univ.filter (fun j => w j = i)).card
/-- Word expansion: each exponent occurs with multiplicity its multinomial coefficient. -/
noncomputable def value {n : ℕ} (d : ℕ) (P : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ := by
  classical
  exact Real.sqrt (∑ w : Fin d → Fin n, if exponent w ∈ P then ∏ j, x (w j) ^ 2 else 0)
theorem main : ∀ (n d : ℕ), 2 ≤ n → 1 ≤ d → ∀ P : Set (Fin n → ℝ), Convex ℝ P → (∀ a ∈ P, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = d) → (∀ x : Sphere n, 0 < value d P x.val) → ∀ μ : Measure (Sphere n), IsProbabilityMeasure μ → (∫ x, 1 / (value d P x.val) ^ (n-1) ∂μ) = 1 := by sorry
end OMA.S_mo_236328
