import Mathlib

/-!
# Polynomial upper approximation with respect to the Gaussian measure

Source: https://mathoverflow.net/questions/47656
Credit: @max-otc

Claim: for every real a, there is a sequence of real polynomials P_n with 1_{[a,∞)}(x) ≤ P_n(x) for all real x,
such that ∫ P_n dγ tends to ∫ 1_{[a,∞)} dγ, where γ is the standard Gaussian measure on ℝ.
Conventions: γ = gaussianReal 0 1; the question is read as holding for every a (the answer expected is yes).
-/

namespace OMA.S_mo_47656

open MeasureTheory ProbabilityTheory Filter Topology

/-- The indicator function of the half-line `[a, ∞)`. -/
noncomputable def halfLineInd (a : ℝ) : ℝ → ℝ := Set.indicator (Set.Ici a) (fun _ => (1 : ℝ))

theorem main : ∀ a : ℝ, ∃ P : ℕ → Polynomial ℝ,
    (∀ n x, halfLineInd a x ≤ (P n).eval x) ∧
    Tendsto (fun n => ∫ x, (P n).eval x ∂(gaussianReal 0 1)) atTop
      (𝓝 (∫ x, halfLineInd a x ∂(gaussianReal 0 1))) := by
  sorry

end OMA.S_mo_47656
