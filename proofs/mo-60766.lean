import OMAStatements.S_mo_60766
import Mathlib
open OMA.S_mo_60766
private theorem vertical (a q y : ℝ) (ha : 0 < a) (hq : 0 < q) (hy : 0 < y) : direction a q (0,y) = (0,1) := by
  let f := fun t : ℝ => q * (-t) / Real.sqrt (t^2+y^2)^3
  have H := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  have odd : (fun t => f (-t)) = fun t => -f t := by
    funext t
    simp [f] <;> ring
  rw [odd, intervalIntegral.integral_neg, neg_neg] at H
  have hx : (∫ t in -a..a, f t) = 0 := by linarith
  let g := fun t : ℝ => q*y / Real.sqrt (t^2+y^2)^3
  have hp (t : ℝ) : 0 < g t := by dsimp [g]; positivity
  have hg : 0 < ∫ t in -a..a, g t := by
    apply intervalIntegral.integral_pos (by linarith)
    · apply Continuous.continuousOn
      apply Continuous.div <;> first | fun_prop | intro t; exact ne_of_gt (by positivity)
    · exact fun t _ => (hp t).le
    · exact ⟨0, ⟨by linarith, ha.le⟩, hp 0⟩
  have hf : field a q (0,y) = (0,∫ t in -a..a, g t) := by
    apply Prod.ext
    · simpa [field, f] using hx
    · simp [field, g]
  simp [direction,hf,Real.sqrt_sq hg.le, hg.ne']
theorem OMA.solution : type_of% @OMA.S_mo_60766.main := by
  intro a q ha hq
  refine ⟨?_, ?_, ?_⟩
  · simp [outward,OMA.S_mo_60766.segment,ha.le]
  · intro s hs
    rw [show direction a q (outward s) = (0,1) from vertical a q s ha hq hs]
    exact ⟨rfl,(hasDerivAt_const s (0:ℝ)).prodMk (hasDerivAt_id s)⟩
  · intro y hy
    refine ⟨by simp [backward], by simp [backward,outward], ?_⟩
    intro s hs
    have h := sub_pos.mpr hs.2
    rw [show direction a q (backward y s) = (0,1) from vertical a q _ ha hq h]
    constructor
    · intro hz
      have hz0 : y - s = 0 := by simpa [backward,OMA.S_mo_60766.segment] using hz.2
      linarith
    · change HasDerivAt (fun x : ℝ => ((0:ℝ), y-x)) (-((0:ℝ),(1:ℝ))) s
      simpa using (hasDerivAt_const s (0:ℝ)).prodMk ((hasDerivAt_const s y).sub (hasDerivAt_id s))
