import Mathlib

/-!
# When a sample covariance can be factored as a single column

Source: https://mathoverflow.net/questions/175866

Write P for the centered, normalized sample matrix, so its covariance is P Pᵀ.
A single-column factor exists exactly when the rows of P are all multiples of one
row vector. If a row has positive variance and the factor exists, one computes it
using inner products against that row alone. This avoids forming the full matrix.
-/

namespace OMA.S_mo_175866

open Matrix
open scoped Matrix

noncomputable def covariance {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ) (i j : Fin d) : ℝ :=
  P i ⬝ᵥ P j

theorem main :
    ∀ (d n : ℕ) (P : Matrix (Fin d) (Fin n) ℝ),
      ((∃ l : Fin d → ℝ, ∀ i j, covariance P i j = l i * l j) ↔
        ∃ (a : Fin d → ℝ) (u : Fin n → ℝ), ∀ i k, P i k = a i * u k) ∧
      (∀ j, 0 < covariance P j j →
        (∃ l : Fin d → ℝ, ∀ i k, covariance P i k = l i * l k) →
        ∀ i k, covariance P i k =
          (covariance P i j / Real.sqrt (covariance P j j)) *
            (covariance P k j / Real.sqrt (covariance P j j))) := by
  sorry

end OMA.S_mo_175866
