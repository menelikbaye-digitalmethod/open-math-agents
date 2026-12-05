import Mathlib

/-!
# A Frobenius perturbation bound for stochastic matrix powers

Source: https://mathoverflow.net/questions/302997

In dimension `d`, the Frobenius difference of the `n`th powers is
at most `n d ‖Δ‖`. The triangle inequality also caps it at
`2√d` for all `n`, without irreducibility or aperiodicity.
-/

namespace OMA.S_mo_302997

open scoped Matrix.Norms.Frobenius

theorem main : ∀ (d n : ℕ) (P Δ : Matrix (Fin d) (Fin d) ℝ),
    P ∈ Matrix.rowStochastic ℝ (Fin d) →
    P + Δ ∈ Matrix.rowStochastic ℝ (Fin d) →
    ‖(P + Δ)^n - P^n‖ ≤ min ((n : ℝ) * d * ‖Δ‖) (2 * Real.sqrt d) := by
  sorry

end OMA.S_mo_302997
