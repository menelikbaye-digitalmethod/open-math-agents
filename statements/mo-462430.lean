import Mathlib

/-!
# Convergence of normalized steps for AdaGrad-norm processes

Source: https://mathoverflow.net/questions/462430
Credit: @CydeWeys

Given an adapted process `(X_n, F_n)` with `X_n > 0` for all `n > 0`,
uniformly bounded conditional `(2 + ε)`-th moments `E[X_n^(2 + ε) | F_{n-1}] ≤ σ`
for some `ε > 0, σ > 0`, and `∑_{k=1}^n X_k^2 → +∞` almost surely, does
`X_n / √(∑_{k=1}^n X_k^2) → 0` almost surely?
-/

namespace OMA.S_mo_462430

open Filter MeasureTheory ProbabilityTheory

open scoped Topology ProbabilityTheory

theorem main :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ),
      Adapted ℱ X →
      (∀ n : ℕ, 0 < n → ∀ ω : Ω, 0 < X n ω) →
      (∃ ε σ : ℝ, 0 < ε ∧ 0 < σ ∧ ∀ n : ℕ, 1 ≤ n →
        P[fun ω => (X n ω) ^ (2 + ε) | ℱ (n - 1)] ≤ᵐ[P] fun _ => σ) →
      (∀ᵐ ω ∂P, Tendsto (fun n => ∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2) atTop atTop) →
      (∀ᵐ ω ∂P, Tendsto (fun n => X n ω / Real.sqrt (∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2))
        atTop (nhds 0)) := by
  sorry

end OMA.S_mo_462430
