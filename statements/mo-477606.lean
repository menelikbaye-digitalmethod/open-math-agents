import Mathlib

/-!
# Convergence of conditional expectations in Lp for non-negative adapted processes

Source: https://mathoverflow.net/questions/477606
Credit: @Aryan-Poonacha

The question: given an adapted process (X_n, F_n) with X_n ≥ 0 for all n > 0 and
∑_{n=1}^∞ X_n = 1, can we conclude that ∑_{n=1}^∞ E(X_n | F_(n-1)) converges in any L_p?
The answers say yes: in every L^p (first answer), in any L^p for p ≥ 1 (second answer, via an
inequality of Garsia).

Formalization notes:
* A comment under the question notes that any can mean some or every; I take the stronger reading
  every, for all finite exponents 1 ≤ p < ∞. The case p = ∞ is not included.
* The filtration is indexed by ℕ, so F_(n-1) for n ≥ 1 is `ℱ n` paired with `X (n + 1)`;
  `X 0` plays no role. Adapted is Mathlib's `Adapted`: each `X n` is `ℱ n`-measurable.
* The hypotheses X_n ≥ 0 and ∑ X_n = 1 are read almost surely.
* Convergence in L_p means: some `S` in L_p with `‖A_N - S‖_p → 0`, where `A_N` is the `N`-th
  partial sum `∑_{n < N} E(X_(n+1) | ℱ n)`.
-/

namespace OMA.S_mo_477606

open MeasureTheory Filter
open scoped ENNReal Topology

universe u

theorem main :
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ),
      Adapted ℱ X →
      (∀ n : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X (n + 1) ω) →
      (∀ᵐ ω ∂μ, HasSum (fun n : ℕ => X (n + 1) ω) 1) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
        ∃ S : Ω → ℝ, MemLp S p μ ∧
          Tendsto (fun N : ℕ => eLpNorm (fun ω =>
            (∑ n ∈ Finset.range N, μ[X (n + 1) | ℱ n] ω) - S ω) p μ) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_477606
