import Mathlib

/-!
# Global first-order minimization of the smoothed margin loss

Source: https://mathoverflow.net/questions/422675
Credit: @pq321

Write each normalized margin as `A i w + q i`, absorbing the label, bandwidth,
threshold and (when fitted) the intercept coordinate. A finite cover by compact
cells can be obtained by intersecting a grid of closed boxes with the feasible
ball. The linear subproblems below use the derivative at the cell centers.
-/

open Set ProbabilityTheory
namespace OMA.S_mo_422675

noncomputable def normalCDF (u : ℝ) : ℝ :=
  1 / 2 + ∫ z in (0 : ℝ)..u, gaussianPDFReal 0 1 z

noncomputable def loss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : Fin n → E →L[ℝ] ℝ) (q : Fin n → ℝ) (w : E) : ℝ :=
  (∑ i, normalCDF (A i w + q i)) / n

noncomputable def linearPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : Fin n → E →L[ℝ] ℝ) (q : Fin n → ℝ) (c w : E) : ℝ :=
  (∑ i, gaussianPDFReal 0 1 (A i c + q i) * A i (w-c)) / n

theorem main :
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ}
      (_hn : 0 < n) (_hk : 0 < k) (A : Fin n → E →L[ℝ] ℝ) (q : Fin n → ℝ)
      (cell : Fin k → Set E) (c : Fin k → E) (δ : ℝ)
      (_hc : ∀ j, IsCompact (cell j)) (_hcenter : ∀ j, c j ∈ cell j)
      (_hr : ∀ j, ∀ w ∈ cell j, ‖w-c j‖ ≤ δ),
      ∃ z : Fin k → E, (∀ j, z j ∈ cell j ∧ IsMinOn (linearPart A q (c j)) (cell j) (z j)) ∧
        ∃ best : Fin k, (∀ j, loss A q (z best) ≤ loss A q (z j)) ∧
          ∀ w ∈ ⋃ j, cell j, loss A q (z best) ≤ loss A q w +
            2 * ((Real.sqrt (2 * Real.pi))⁻¹ * (∑ i, ‖A i‖ ^ 2) / n) * δ ^ 2) ∧
    (∀ b : ℝ, ∃ b' : ℝ, normalCDF (-b') < normalCDF (-b)) := by
  sorry

end OMA.S_mo_422675
