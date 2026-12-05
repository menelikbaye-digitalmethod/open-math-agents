import OMAStatements.S_mo_383289
import Mathlib
open Set MeasureTheory Metric OMA.S_mo_383289
private theorem cap {d : ℕ} [NeZero d] (a : ℝ) (x : E d) (h : x ∈ closedBall 0 1) (hx : a^2 ≤ a*x (0 : Fin d)) : x ∈ closedBall (EuclideanSpace.single (0 : Fin d) a) (Real.sqrt (1-a^2)) := by
  rw [mem_closedBall, dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  rw [norm_sub_sq_real, EuclideanSpace.inner_single_right, EuclideanSpace.norm_single]
  have hh : ‖x‖ ≤ 1 := by simpa using h
  simp [Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (by norm_num : (0:ℝ) ≤ 1) (norm_nonneg x))]

theorem OMA.solution : type_of% @OMA.S_mo_383289.main := by
  intro d n _ _ Ω _ μ _ X b hX hb p hp hr t ht
  have ht0 := ht.1
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (sub_le_self _ hp.1)
  let r := Real.sqrt (1-t^2)
  have hrp : 0 < r := Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.mpr ht1) (show 0 < 1+t by linarith)])
  let B := fun a : ℝ => closedBall (EuclideanSpace.single (0 : Fin d) a) r
  have vol (a : ℝ) : volume.real (B a) / volume.real (closedBall (0:E d) 1) ≤ r^d := by
    apply div_le_of_le_mul₀ (by positivity) (by positivity)
    simp [B, Measure.real, EuclideanSpace.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hrp.le]
  let A := fun i : Fin n => X i ⁻¹' {x : E d | t < |x (0 : Fin d)|}
  have hA (i : Fin n) : μ.real (A i) ≤ 2*r^d := by
    change μ.real (X i ⁻¹' {x : E d | t < |x (0 : Fin d)|}) ≤ _
    rw [hX i _ (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) 0).abs).measurableSet]
    have sub : {x : E d | t < |x (0 : Fin d)|} ∩ closedBall 0 1 ⊆ B t ∪ B (-t) := by
      intro x hx
      have hh : t < |x (0 : Fin d)| := hx.1
      rcases lt_abs.mp hh with h|h
      · left; exact cap t x hx.2 (by nlinarith [mul_le_mul_of_nonneg_left h.le ht0.le])
      · right; simpa [B,r] using cap (-t) x hx.2 (by nlinarith [mul_le_mul_of_nonneg_left h.le ht0.le])
    have hfin : volume (B t ∪ B (-t)) ≠ ⊤ := measure_union_ne_top (measure_closedBall_lt_top.ne) (measure_closedBall_lt_top.ne)
    calc _ ≤ volume.real (B t ∪ B (-t)) / _ := div_le_div_of_nonneg_right (measureReal_mono sub hfin) (by positivity)
         _ ≤ (volume.real (B t) + volume.real (B (-t))) / _ := div_le_div_of_nonneg_right (measureReal_union_le _ _) (by positivity)
         _ ≤ _ := by rw [add_div]; linarith [vol t, vol (-t)]
  let R := {w | Disjoint (convexHull ℝ (range (fun i => X i w))) {z | z (0 : Fin d) = b w}}
  have inc : {w | t < |b w|} ⊆ R ∪ ⋃ i, A i := by
    intro w hw
    by_cases h : w ∈ ⋃ i, A i
    · exact Or.inr h
    left
    apply Set.disjoint_left.mpr
    intro z hz he
    have hnot : ∀ i : Fin n, ¬ w ∈ A i := fun i hi => h (mem_iUnion.mpr ⟨i,hi⟩)
    have hh : convexHull ℝ (range (fun i => X i w)) ⊆ {y : E d | |y (0 : Fin d)| ≤ t} := by
      apply convexHull_min
      · rintro _ ⟨i,rfl⟩
        change |X i w 0| ≤ t
        exact le_of_not_gt (hnot i)
      · intro x hx y hy a c ha hc hac
        change |a * x 0 + c * y 0| ≤ _
        calc _ ≤ _ := abs_add_le _ _
             _ = a*|x 0|+c*|y 0| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hc]
             _ ≤ a*t+c*t := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
             _ = _ := by rw [← add_mul,hac,one_mul]
    have hzt : |z 0| ≤ t := hh hz
    change z 0 = b w at he
    rw [he] at hzt
    exact (not_lt_of_ge hzt) hw
  have H := (measureReal_mono inc (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  rw [hb _ ⟨ht0.le,ht1.le⟩] at H
  have K := (measureReal_iUnion_fintype_le A).trans (Finset.sum_le_sum (fun i _ => hA i))
  simp at K
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos hrp d))).2
  change μ.real R ≤ p at hr
  linarith
