import Mathlib

namespace OMA.S_mo_19184

open scoped NNReal
open ProbabilityTheory

/-- Zero-weight observations do not enter the clustering likelihood.
Labels are uniform and coordinates are independent Gaussians. -/
noncomputable def joint {n k d : ℕ} (w v : Fin n → ℝ≥0)
    (x : Fin n → Fin d → ℝ) (c : Fin k → Fin d → ℝ) (z : Fin n → Fin k) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => w i ≠ 0),
    (1 / (k : ℝ)) * ∏ j, gaussianPDFReal (c (z i) j) (v i) (x i j)

noncomputable def cost {n k d : ℕ} (w : Fin n → ℝ≥0)
    (x : Fin n → Fin d → ℝ) (c : Fin k → Fin d → ℝ) (z : Fin n → Fin k) : ℝ :=
  ∑ i, (w i : ℝ) * ∑ j, (x i j - c (z i) j) ^ 2

theorem main : ∀ (n k d : ℕ), 0 < k → ∀ w : Fin n → ℝ≥0,
    ∃ v : Fin n → ℝ≥0, (∀ i, 0 < v i) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (x : Fin n → Fin d → ℝ) (c : Fin k → Fin d → ℝ) (z : Fin n → Fin k),
        joint w v x c z = C * Real.exp (-cost w x c z / 2) := by
  sorry

end OMA.S_mo_19184
