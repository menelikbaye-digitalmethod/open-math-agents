import OMAStatements.S_mo_488945
import Mathlib
open MeasureTheory Filter Set
open OMA.S_mo_488945
open scoped Topology
 theorem OMA.solution : type_of% @OMA.S_mo_488945.main := by
  intro m hm _ hn ⟨p,hp⟩ hs a ha j C
  have hc : HasCompactSupport m := HasCompactSupport.intro (K := Icc (-2:ℝ) 2) isCompact_Icc (by
    intro x hx
    rcases lt_or_ge x (-2) with h | h
    · apply hs x
      right
      rw [abs_of_neg (by linarith : x < 0)]
      linarith
    · have h' : 2 < x := lt_of_not_ge (by
        intro h2
        exact hx ⟨h, h2⟩)
      apply hs x
      right
      rw [abs_of_nonneg (by linarith : 0 ≤ x)]
      exact h')
  have hi : Integrable m := hm.continuous.integrable_of_hasCompactSupport hc
  have hk : Continuous (kernel m j) := by
    unfold kernel
    apply continuous_const.mul
    apply MeasureTheory.continuous_of_dominated (bound := m)
    · intro t
      apply Continuous.aestronglyMeasurable
      have cm := hm.continuous
      fun_prop
    · intro t
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn ξ)]
      exact mul_le_of_le_one_right (hn ξ) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
    · exact hi
    · filter_upwards with ξ
      fun_prop
  have hk0 : 0 < kernel m j 0 := by
    simpa [kernel] using mul_pos (show 0 < (2:ℝ)^j by positivity)
      (integral_pos_of_integrable_nonneg_nonzero hm.continuous hi hn hp)
  let D := C * (2:ℝ)^((j:ℝ)*a)
  let w := fun y : ℝ => (1+y^2)^(a/2)
  have hw : Continuous w := by dsimp [w]; fun_prop (disch := positivity)
  let x := (max D 1 + 1)^(2/a)
  have hwx : D < w x := by
    have h : x^(a/2) = max D 1 + 1 := by
      dsimp [x]
      rw [← Real.rpow_mul (by linarith [le_max_right D 1])]
      rw [show 2/a*(a/2) = 1 by field_simp, Real.rpow_one]
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ x)
      (by nlinarith [sq_nonneg (x-1)] : x ≤ 1+x^2) (by positivity : 0 ≤ a/2)
    dsimp [w]
    rw [h] at hh
    linarith [le_max_left D 1]
  let k := fun y : ℝ => kernel m j (x-y)
  have ck : Continuous k := hk.comp (continuous_const.sub continuous_id)
  let s := {y | 0 < k y ∧ D < w y}
  have hso : IsOpen s := (isOpen_lt continuous_const ck).inter (isOpen_lt continuous_const hw)
  have hxs : x ∈ s := ⟨by simpa [k] using hk0, hwx⟩
  obtain ⟨f,hfs,hfc,hfd,hfr,hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hso.mem_nhds hxs)
  refine ⟨f,x,hfd,hfc,?_⟩
  have fn (y) : 0 ≤ f y := (hfr ⟨y,rfl⟩).1
  have mem (y) (h : f y ≠ 0) : y ∈ s := hfs (subset_tsupport f h)
  have pos (y) : 0 ≤ k y * f y := by
    by_cases h : f y = 0
    · simp [h]
    · exact mul_nonneg (mem y h).1.le (fn y)
  have int1 : Integrable (fun y => k y * f y) := (ck.mul hfd.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have int2 : Integrable (fun y => k y * (w y * f y)) := (ck.mul (hw.mul hfd.continuous)).integrable_of_hasCompactSupport hfc.mul_left.mul_left
  have diff : 0 < ∫ y, k y * (w y * f y) - D * (k y * f y) := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := x)
      ((ck.mul (hw.mul hfd.continuous)).sub (continuous_const.mul (ck.mul hfd.continuous)))
      (int2.sub (int1.const_mul D))
    · intro y
      change 0 ≤ k y * (w y * f y) - D * (k y * f y)
      by_cases h : f y = 0
      · simp [h]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (mem y h).2.le) (pos y)]
    · change (k x * (w x * f x) - D * (k x * f x)) ≠ 0
      rw [hfx]
      exact ne_of_gt (by nlinarith [mul_pos (sub_pos.mpr hwx) hxs.1])
  rw [integral_sub int2 (int1.const_mul D), integral_const_mul] at diff
  change D * |∫ y, k y * f y| < |∫ y, k y * (w y * f y)|
  rw [abs_of_nonneg (integral_nonneg pos)]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)
