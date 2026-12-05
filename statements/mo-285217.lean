import Mathlib

open scoped BigOperators

namespace OMA.S_mo_285217

/-- Squared residual loss for a design matrix with `n` observations. -/
noncomputable def residualLoss {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (y : Fin n → ℝ) (β : Fin d → ℝ) : ℝ :=
  (∑ i, (y i - ∑ j, X i j * β j) ^ 2) / 2

/-- For either the residual loss or the summed negative log-likelihood, using a
sum loss with an observation-count penalty is equivalent to using the mean loss
with the original penalty. Rescaling the penalty by `lam / n` also gives exact
equality with the convention that puts `lam` outside the sum. -/
theorem main :
    ∀ (n d : ℕ), 0 < n →
    ∀ (X : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
      (ℓ : Fin n → (Fin d → ℝ) → ℝ) (p : ℝ → ℝ) (lam : ℝ),
    ∀ L ∈ ({residualLoss X y, fun β => -∑ i, ℓ i β} : Set ((Fin d → ℝ) → ℝ)),
      (∀ β, L β + (n : ℝ) * ∑ j, (lam / n) * p |β j| =
        L β + lam * ∑ j, p |β j|) ∧
      (∀ β γ,
        L β + (n : ℝ) * ∑ j, p |β j| ≤ L γ + (n : ℝ) * ∑ j, p |γ j| ↔
        L β / n + ∑ j, p |β j| ≤ L γ / n + ∑ j, p |γ j|) := by
  sorry

end OMA.S_mo_285217
