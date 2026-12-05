import OMAStatements.S_mo_286182
import Mathlib

open OMA.S_mo_286182 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_286182.main := by
  intro n hn G hG h0 ω a hω hunit u v
  have hP (r : ℝ) : HasFDerivAt (polar ω)
      (r • ((fderiv ℝ ω a).comp (ContinuousLinearMap.snd ℝ ℝ (E n))) +
       (ContinuousLinearMap.fst ℝ ℝ (E n)).smulRight (ω a)) (r,a) := by
    have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := (r,a))
    have h2 := (hω.differentiableAt (by norm_num)).hasFDerivAt.comp (r,a) (hasFDerivAt_snd (𝕜 := ℝ) (p := (r,a)))
    exact h1.smul h2
  have calcG (r : ℝ) : polarMetric G ω (r,a) u v =
      G (r • ω a) (r • fderiv ℝ ω a u.2 + u.1 • ω a)
        (r • fderiv ℝ ω a v.2 + v.1 • ω a) := by
    unfold polarMetric
    rw [(hP r).fderiv]
    simp [polar]
  have hz : polarMetric G ω (0,a) u v = u.1 * v.1 := by
    rw [calcG]
    simp [h0, hunit, mul_comm]
  refine ⟨hz, ?_⟩
  rw [← hz]
  change ContinuousAt (fun r : ℝ => polarMetric G ω (r,a) u v) 0
  simp only [calcG]
  have hc : ContinuousAt (fun r : ℝ => G (r • ω a)) 0 := by
    apply ContinuousAt.comp (g := G) (f := fun r : ℝ => r • ω a)
    · simpa using hG
    · fun_prop
  exact (hc.clm_apply (g := fun r : ℝ => r • fderiv ℝ ω a u.2 + u.1 • ω a) (by fun_prop)).clm_apply (g := fun r : ℝ => r • fderiv ℝ ω a v.2 + v.1 • ω a) (by fun_prop)
