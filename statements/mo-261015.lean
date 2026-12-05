import Mathlib

/-!
# A Gronwall-type inequality with conditional expectations

Source: https://mathoverflow.net/questions/261015 (CC BY-SA 4.0)
Credit: @marcusbuffett

Question (MathOverflow 261015, 2017). Let `X_n` and `U_n` be discrete-time processes adapted to
a filtration `F_n`, with `X_n > 0`, `U_n ∈ (0, 1)`, and
`E[X_(n+1) | F_n] ≤ a - ∑_(k=0)^n U_k X_k` for every `n`. Let `T` be an almost surely bounded
stopping time. Does `E[X_T] ≤ a E[∏_(k=0)^(T-1) (1 - U_k)]` hold?

`main` states that it does.

Conventions:
* The probability space is `(Ω, μ)`, the filtration is a Mathlib `Filtration ℕ`, and the
  hypothesis on conditional expectations holds `μ`-almost everywhere.
* Every `X_n` is assumed integrable, so that its conditional expectation is the usual one.
* `T` is bounded everywhere by a constant `N` (which only strengthens the hypotheses).
-/

namespace OMA.S_mo_261015

open MeasureTheory

/-- The inequality asked about. -/
theorem main : ∀ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (ℱ : Filtration ℕ m) (X U : ℕ → Ω → ℝ) (a : ℝ) (T : Ω → ℕ),
    Adapted ℱ X → Adapted ℱ U → (∀ n, Integrable (X n) μ) →
    (∀ n ω, 0 < X n ω) → (∀ n ω, 0 < U n ω ∧ U n ω < 1) →
    (∀ n, μ[X (n + 1) | ℱ n] ≤ᵐ[μ] fun ω => a - ∑ k ∈ Finset.range (n + 1), U k ω * X k ω) →
    IsStoppingTime ℱ (fun ω => (T ω : ℕ)) → (∃ N : ℕ, ∀ ω, T ω ≤ N) →
    ∫ ω, X (T ω) ω ∂μ ≤ a * ∫ ω, ∏ k ∈ Finset.range (T ω), (1 - U k ω) ∂μ := by
  sorry

end OMA.S_mo_261015
