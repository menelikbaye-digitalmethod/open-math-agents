import OMAStatements.S_mo_164141
import Mathlib
open OMA.S_mo_164141 MeasureTheory Set Real
noncomputable section
private lemma ui (w : W) : IntervalIntegrable (fun x => w.u x ^ 2) volume 0 π := (w.cont.pow 2).intervalIntegrable_of_Icc pi_pos.le
private lemma ii (w : W) : IntervalIntegrable (fun x => sqrt (w.v x^2+w.u x^2)) volume 0 π := by
  have h := w.sq.add (ui w)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le] at h ⊢
  apply (h.abs.add (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne)).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable)
  filter_upwards with x
  change ‖sqrt (w.v x^2+w.u x^2)‖ ≤ |w.v x^2+w.u x^2| + 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  constructor <;> nlinarith [abs_nonneg (w.v x^2+w.u x^2), le_abs_self (w.v x^2+w.u x^2), sq_nonneg |w.v x^2+w.u x^2|]
private def step (t k : ℝ) := {x : ℝ | x ≤ t}.indicator (fun _ => k)
private lemma si (t k a b : ℝ) : IntervalIntegrable (step t k) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Iic
private lemma ss (t k : ℝ) : (fun x => step t k x ^ 2) = step t (k^2) := by ext x; by_cases h : x ≤ t <;> simp [step, Set.indicator, h]
private lemma prim {t : ℝ} (ht : 0 ≤ t) (k : ℝ) {x : ℝ} (hx : 0 ≤ x) : (∫ y in (0:ℝ)..x, step t k y) = min x t * k := by
  by_cases h : t ≤ x
  · rw [min_eq_right h, step, intervalIntegral.integral_indicator ⟨ht,h⟩]; simp
  · rw [min_eq_left (by linarith)]
    calc
      _ = ∫ _ in (0:ℝ)..x, k := intervalIntegral.integral_congr (by intro y hy; rw [uIcc_of_le hx] at hy; simp [step, Set.indicator, show y ≤ t by linarith [hy.2]])
      _ = _ := by simp
private def spike (k : ℝ) (hk : 0 < k) : W where
  u x := min x k⁻¹ * k
  v := step k⁻¹ k
  cont := by fun_prop
  intv := si ..
  sq := by rw [ss]; exact si ..
  ftc x hx := by rw [prim (inv_nonneg.mpr hk.le) k hx.1, min_eq_left (inv_nonneg.mpr hk.le)]; ring
private lemma bounds (k : ℝ) (hk : 1 ≤ k) : let w := spike k (by linarith); k ≤ N w ∧ J w ≤ π/2 ∧ I w ≤ π+1 := by
  dsimp only
  let w := spike k (by linarith)
  change k ≤ N w ∧ J w ≤ π/2 ∧ I w ≤ π+1
  have hp : 0 < k := by linarith
  have ht : k⁻¹ ≤ π := le_trans (inv_le_one_of_one_le₀ hk) (by linarith [Real.pi_gt_three])
  have hu (x : ℝ) (hx : x ∈ Icc 0 π) : 0 ≤ w.u x ∧ w.u x ≤ 1 := by
    change 0 ≤ min x k⁻¹ * k ∧ min x k⁻¹ * k ≤ 1
    exact ⟨mul_nonneg (le_min hx.1 (inv_nonneg.mpr hp.le)) hp.le, by simpa [hp.ne'] using mul_le_mul_of_nonneg_right (min_le_right x k⁻¹) hp.le⟩
  have hv (x : ℝ) : 0 ≤ w.v x := by change 0 ≤ step _ _ _; by_cases h : x ≤ k⁻¹ <;> simp [step, Set.indicator,h,hp.le]
  have vd : (∫ x in (0:ℝ)..π, w.v x) = 1 := by change (∫ x in (0:ℝ)..π, step _ _ x) = _; simp [prim (inv_nonneg.mpr hp.le) k pi_pos.le, min_eq_right ht, hp.ne']
  have vs : (∫ x in (0:ℝ)..π, w.v x^2) = k := by change (∫ x in (0:ℝ)..π, step _ _ x ^ 2) = _; rw [ss, prim (inv_nonneg.mpr hp.le) _ pi_pos.le, min_eq_right ht]; field_simp
  constructor
  · unfold N J; linarith [intervalIntegral.integral_nonneg (μ := volume) pi_pos.le (fun x (_ : x ∈ Icc 0 π) => sq_nonneg (w.u x))]
  constructor
  · have h := intervalIntegral.integral_mono_on pi_pos.le (ui w) (intervalIntegrable_const (c := (1:ℝ))) (fun x hx => by nlinarith [(hu x hx).1,(hu x hx).2, mul_nonneg (hu x hx).1 (sub_nonneg.mpr (hu x hx).2)])
    simp at h; unfold J; linarith
  · have h := intervalIntegral.integral_mono_on pi_pos.le (ii w) (w.intv.add (intervalIntegrable_const (c := (1:ℝ)))) (fun x hx => Real.sqrt_le_iff.mpr ⟨by change 0 ≤ w.v x + 1; linarith [hv x], by change w.v x ^ 2 + w.u x ^ 2 ≤ (w.v x + 1)^2; nlinarith [hv x,(hu x hx).1,(hu x hx).2,mul_nonneg (hu x hx).1 (sub_nonneg.mpr (hu x hx).2)]⟩)
    rw [intervalIntegral.integral_add w.intv intervalIntegrable_const] at h; simpa [I,vd,add_comm] using h

theorem OMA.solution : type_of% @OMA.S_mo_164141.main := by
  constructor
  · intro w hw B
    obtain ⟨x,hx,hn⟩ := hw
    have hj : 0 < J w := by unfold J; apply div_pos _ (by norm_num); exact intervalIntegral.integral_pos pi_pos (w.cont.pow 2) (fun _ _ => sq_nonneg _) ⟨x,hx,sq_pos_of_ne_zero hn⟩
    have hi : 0 < I w := by
      apply lt_of_lt_of_le (intervalIntegral.integral_pos pi_pos w.cont.abs (fun _ _ => abs_nonneg _) ⟨x,hx,abs_pos.mpr hn⟩)
      apply intervalIntegral.integral_mono_on pi_pos.le (w.cont.abs.intervalIntegrable_of_Icc pi_pos.le) (ii w)
      intro y _; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w.v y)])
    let M := max 1 (max (B / J w) (B / I w))
    have hm : 1 ≤ M := le_max_left ..
    have hj' : B ≤ M * J w := (div_le_iff₀ hj).mp ((le_max_left ..).trans (le_max_right ..))
    have hi' : B ≤ M * I w := (div_le_iff₀ hi).mp ((le_max_right ..).trans (le_max_right ..))
    have hN : 0 < N w := by unfold N; linarith [intervalIntegral.integral_nonneg (μ := volume) pi_pos.le (fun x (_ : x ∈ Icc 0 π) => sq_nonneg (w.v x))]
    refine ⟨M^2*N w, ?_⟩; intro a ha
    have hh := (mul_le_mul_iff_left₀ hN).mp ha
    have hab : M ≤ |a| := le_of_sq_le_sq (by simpa only [sq_abs] using hh) (abs_nonneg a)
    exact ⟨hj'.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (M-1)]) hj.le),hi'.trans (mul_le_mul_of_nonneg_right hab hi.le)⟩
  · constructor <;> intro h
    · obtain ⟨R,hR⟩ := h (π/2+1); let k := max 1 R; have hk : 1 ≤ k := le_max_left ..; obtain ⟨hn,hj,_⟩ := bounds k hk; have := hR _ ((le_max_right 1 R).trans hn); linarith
    · obtain ⟨R,hR⟩ := h (π+2); let k := max 1 R; have hk : 1 ≤ k := le_max_left ..; obtain ⟨hn,_,hi⟩ := bounds k hk; have := hR _ ((le_max_right 1 R).trans hn); linarith
