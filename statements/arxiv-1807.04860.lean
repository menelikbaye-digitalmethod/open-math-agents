import Mathlib

/-!
# Tightness of the recentered maximum of a random model of log |ζ| on the critical line

Source: https://arxiv.org/abs/1807.04860
Credit: Sudharsan Rajendiran

arXiv 1807.04860 (Arguin and Ouimet) studies the random field
X_T(h) = ∑_{p ≤ T prime} Re(U_p p^(-ih)) / √p, h ∈ [0,1], where (U_p) are i.i.d. uniform random
variables on the unit circle (Harper's model for log |ζ(1/2 + i(T + h))|). Arguin, Belius and
Harper (arXiv 1506.00629) found the first two orders of the maximum,
max_{h ∈ [0,1]} X_T(h) = log log T - (3/4) log log log T + lower order terms. The abstract states
that the tightness of the recentered maximum is still an open problem. This file states that
tightness: the family max_{h ∈ [0,1]} X_T(h) - (log log T - (3/4) log log log T) is tight as T → ∞.

Conventions: U_p = exp(i θ_p) with θ_p uniform on [0, 2π], so Re(U_p p^(-ih)) = cos(θ_p - h log p).
The angles θ are indexed by all natural numbers (only primes are used), mutually independent and
uniform. Tightness: for every ε > 0 there are K and T₀ with
P(|max_{h ∈ [0,1]} X_T(h) - m_T| > K) ≤ ε for all T ≥ T₀. The maximum is the supremum of the
(continuous) function h ↦ X_T(h) over [0,1]; probabilities of events are taken with the measure
(as an outer measure).
-/

namespace OMA.S_arxiv_1807_04860

open Real

/-- The random field X_T(h) = ∑_{p ≤ T prime} cos(θ_p - h log p) / √p for fixed angles θ. -/
noncomputable def X (θ : ℕ → ℝ) (T h : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
    Real.cos (θ p - h * Real.log p) / Real.sqrt p

/-- The maximum of h ↦ X_T(h) over h ∈ [0,1]. -/
noncomputable def M (θ : ℕ → ℝ) (T : ℝ) : ℝ :=
  sSup ((fun h => X θ T h) '' Set.Icc (0 : ℝ) 1)

/-- The recentering m_T = log log T - (3/4) log log log T. -/
noncomputable def m (T : ℝ) : ℝ :=
  Real.log (Real.log T) - 3 / 4 * Real.log (Real.log (Real.log T))

theorem main :
    ∀ (Ω : Type) [MeasureTheory.MeasureSpace Ω]
      [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
      (θ : ℕ → Ω → ℝ),
      ProbabilityTheory.iIndepFun θ (MeasureTheory.volume : MeasureTheory.Measure Ω) →
      (∀ p, MeasureTheory.pdf.IsUniform (θ p) (Set.Icc (0 : ℝ) (2 * Real.pi))
        (MeasureTheory.volume : MeasureTheory.Measure Ω)) →
      ∀ ε : ℝ, 0 < ε → ∃ K T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        (MeasureTheory.volume : MeasureTheory.Measure Ω)
          {ω | K < |M (fun p => θ p ω) T - m T|} ≤ ENNReal.ofReal ε := by
  sorry

end OMA.S_arxiv_1807_04860
