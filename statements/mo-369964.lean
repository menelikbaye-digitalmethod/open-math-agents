import Mathlib

/-!
# A limit question involving Cramér's decomposition of normal random variables

Source: https://mathoverflow.net/questions/369964

Let `X N` and `Y N` be sequences of real-valued random variables on a probability space `(Ω, P)`
with `E[X N] = E[Y N] = 0` and `E[(X N)^2] = 1`, and suppose that for some real sequence `a N`,
`|E[exp (λ X N)] * E[exp (λ Y N)] * exp (-a_N^2 λ^2 / 2) - 1| → 0`
uniformly on compact subsets of `ℂ`. Does it follow that `X N` converges in distribution to the
standard normal distribution `N(0, 1)`?
-/

namespace OMA.S_mo_369964

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : ℕ → Ω → ℝ) (a : ℕ → ℝ)
      (hXm : ∀ N, Measurable (X N)),
      (∀ N, Measurable (Y N)) →
      (∀ N, Integrable (X N) P) →
      (∀ N, Integrable (Y N) P) →
      (∀ N, Integrable (fun ω => (X N ω) ^ 2) P) →
      (∀ N (lam : ℂ), Integrable (fun ω => Complex.exp (lam * (X N ω : ℂ))) P) →
      (∀ N (lam : ℂ), Integrable (fun ω => Complex.exp (lam * (Y N ω : ℂ))) P) →
      (∀ N, ∫ ω, X N ω ∂P = 0) →
      (∀ N, ∫ ω, Y N ω ∂P = 0) →
      (∀ N, ∫ ω, (X N ω) ^ 2 ∂P = 1) →
      (∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn
          (fun N (lam : ℂ) =>
            complexMGF (X N) P lam * complexMGF (Y N) P lam *
              Complex.exp (-((a N : ℂ) ^ 2 * lam ^ 2 / 2)))
          (fun _ => (1 : ℂ)) atTop K) →
      Tendsto
        (fun N => ProbabilityMeasure.map ⟨P, inferInstance⟩ (hXm N).aemeasurable)
        atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  sorry

end OMA.S_mo_369964
