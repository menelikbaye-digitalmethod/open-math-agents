import Mathlib

/-!
# The Riemann–Liouville kernel k₂ lies in Lᵖ(0,T) for p < 1/(1−α), and its L² mass on (0,a)

Source: https://arxiv.org/abs/2309.13597 (Alessandro Bondi, Franco Flandoli, On the Kolmogorov
equation associated with Volterra equations and Fractional Brownian Motion, Remark 2 and the
computation in the proof of Lemma 9)

The kernel is defined in equation (k_f):

> k₂(t) = (1/Γ(α)) t^{α−1}, t > 0, for some α ∈ (1/2, 1).

> Remark 2. For every p ∈ (2, (1−α)^{−1}), the fractional kernel k₂ in (k_f) belongs to the
> space L^p(0,T; ℝ).

> Recalling that (see (k_f)) k₂(u) = (1/Γ(α)) u^{α−1}, α ∈ (1/2,1), u > 0, for every r ∈ [s,t]
> we have ∫₀^{t−r} |k₂(ξ)|² dξ = (1/((Γ(α))² (2α−1))) |t−r|^{2α−1}.

What is stated: for every α ∈ (1/2, 1): (1) for every T > 0 and every real p with
2 < p < (1−α)^{−1}, the function k₂ belongs to L^p of the interval (0,T) with Lebesgue measure;
(2) for every a ≥ 0 (in the source a = t − r with r ≤ t), ∫₀^a |k₂(ξ)|² dξ = a^{2α−1}/(Γ(α)²(2α−1)).

Conventions: Γ is `Real.Gamma`; t^{α−1} is `Real.rpow`. The source defines k₂ only for t > 0; the
Lean function `k2 α` is the same formula on all of ℝ, which only matters on the Lebesgue-null set
{0} (where Mathlib's 0^{α−1} = 0) since only its restriction to (0,T), resp. [0,a], enters.
Membership k₂ ∈ L^p(0,T; ℝ) is `MeasureTheory.MemLp (k2 α) (ENNReal.ofReal p)` for Lebesgue measure
restricted to `Set.Ioo 0 T`; the integral in (2) is the interval integral from 0 to a.
-/

namespace OMA.S_arxiv_2309_13597

/-- The fractional (Riemann–Liouville) kernel k₂(t) = t^{α−1} / Γ(α). -/
noncomputable def k2 (α : ℝ) (t : ℝ) : ℝ := t ^ (α - 1) / Real.Gamma α

theorem main :
    ∀ α : ℝ, 1 / 2 < α → α < 1 →
      (∀ T : ℝ, 0 < T → ∀ p : ℝ, 2 < p → p < (1 - α)⁻¹ →
        MeasureTheory.MemLp (k2 α) (ENNReal.ofReal p)
          (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T))) ∧
      (∀ a : ℝ, 0 ≤ a →
        ∫ ξ in (0 : ℝ)..a, |k2 α ξ| ^ 2 = a ^ (2 * α - 1) / (Real.Gamma α ^ 2 * (2 * α - 1))) := by
  sorry

end OMA.S_arxiv_2309_13597
