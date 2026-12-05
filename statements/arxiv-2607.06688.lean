import Mathlib

/-!
# Energy dissipation along the momentum flow

Vestislav Apostolov, Brent Pym, and Jeffrey Streets,
*Poisson K-stability and the semiclassical Yau–Tian–Donaldson correspondence*,
Lemma 5.4. https://arxiv.org/abs/2607.06688

The energy is half the squared norm of the moment map. Along the momentum flow
in its equivalent form (23), its derivative is minus the squared length of
the symplectic dual of its differential. The squared length uses the
J-invariant part of the taming form, as in the paper.
-/

namespace OMA.S_arxiv_2607_06688

noncomputable def metricSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (ω : E →L[ℝ] ℝ) (ωJ : E →L[ℝ] ℝ) (v : E) : ℝ :=
  (ω (J v) + ωJ (J (J v))) / 2

theorem main : ∀ {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [FiniteDimensional ℝ K]
    (U : Set E) (_hU : IsOpen U) (J : E →L[ℝ] E)
    (hJ : ∀ v, J (J v) = -v)
    (ω : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (hω : ∀ x ∈ U, ∀ v, ω x v v = 0)
    (_htame : ∀ x ∈ U, ∀ v ≠ 0, 0 < ω x v (J v))
    (μ : E → K) (p : ℝ → E) (t : ℝ) (hp : p t ∈ U)
    (df : E →L[ℝ] ℝ) (v : E)
    (hd : HasFDerivAt (fun x => ‖μ x‖ ^ 2 / 2) df (p t))
    (hdual : ω (p t) v = df) (hflow : HasDerivAt p (-(J v)) t),
    HasDerivAt (fun s => ‖μ (p s)‖ ^ 2 / 2)
      (-metricSq J (ω (p t) v) (ω (p t) (J v)) v) t := by
  sorry

end OMA.S_arxiv_2607_06688
