import OMAStatements.S_mo_418998
import Mathlib
open Set MeasureTheory OMA.S_mo_418998

private theorem center_eq (p q : Plane → ℝ) {R : ℝ} (hR : 0 < R)
    (hp : ContinuousOn p (Metric.ball 0 R)) (hq : ContinuousOn q (Metric.ball 0 R))
    (h : ∀ r ∈ Ioo 0 R, (∫ z in Metric.ball 0 r, p z) = ∫ z in Metric.ball 0 r, q z) : p 0 = q 0 := by
  suffices aux : ∀ (a b : Plane → ℝ), ContinuousOn a (Metric.ball 0 R) →
      ContinuousOn b (Metric.ball 0 R) →
      (∀ r ∈ Ioo 0 R, (∫ z in Metric.ball 0 r, a z) = ∫ z in Metric.ball 0 r, b z) →
      ¬ a 0 < b 0 by
    exact le_antisymm (le_of_not_gt (aux q p hq hp fun r hr => (h r hr).symm))
      (le_of_not_gt (aux p q hp hq h))
  intro a b ha hb hab hlt
  have hm : (0 : Plane) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  let c := (b 0 - a 0) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hh : ContinuousAt (fun z => b z - a z) 0 :=
    (hb.continuousAt (Metric.isOpen_ball.mem_nhds hm)).sub
      (ha.continuousAt (Metric.isOpen_ball.mem_nhds hm))
  have hn : {z | c < b z - a z} ∈ nhds (0 : Plane) := hh (Ioi_mem_nhds (by dsimp [c]; linarith))
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hn
  let r := min δ R / 2
  have hr : 0 < r := half_pos (lt_min hδ hR)
  have hrδ : r < δ := (half_lt_self (lt_min hδ hR)).trans_le (min_le_left ..)
  have hrR : r < R := (half_lt_self (lt_min hδ hR)).trans_le (min_le_right ..)
  have hae : IntegrableOn a (Metric.ball 0 r) :=
    ((ha.mono (Metric.closedBall_subset_ball hrR)).integrableOn_compact (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
  have hbe : IntegrableOn b (Metric.ball 0 r) :=
    ((hb.mono (Metric.closedBall_subset_ball hrR)).integrableOn_compact (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
  have hi : (∫ z in Metric.ball (0 : Plane) r, c) ≤ ∫ z in Metric.ball 0 r, (b z - a z) := by
    apply setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) (hbe.sub hae) Metric.isOpen_ball.measurableSet
    intro z hz
    exact le_of_lt (hs (Metric.ball_subset_ball hrδ.le hz))
  rw [integral_sub hbe hae, hab r ⟨hr, hrR⟩, sub_self] at hi
  rw [setIntegral_const, smul_eq_mul] at hi
  exact (not_le_of_gt (mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne) hc)) hi

theorem OMA.solution : type_of% @OMA.S_mo_418998.main := by
  intro E F _ _ _ _ U V f J K ω η hU hV hf hfd hω hη hJ hK hs ht hex hd x hx
  let A := fderiv ℝ f x
  have hdiag (v : E) : A (J x v) = K (f x) (A v) ∧ η (f x) (A v) (A (J x v)) = ω x v (J x v) := by
    obtain ⟨R, hR, u, hu, hv, hmaps, hud, hj⟩ := hex x hx v
    have hz : (0 : Plane) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
    obtain ⟨hk, ha⟩ := hd R u hR hmaps hud hj
    have hcomp : fderiv ℝ (f ∘ u) 0 = A.comp (fderiv ℝ u 0) := by
      rw [fderiv_comp 0 ((hfd.differentiableOn one_ne_zero _ (hmaps hz)).differentiableAt (hU.mem_nhds (hmaps hz))) ((hud.differentiableOn one_ne_zero _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)), hu]
    have he : fderiv ℝ u 0 Complex.I = J x v := by simpa [rot, hu, hv] using hj 0 hz 1
    have hcd : ContDiffOn ℝ 1 (f ∘ u) (Metric.ball 0 R) := hfd.comp hud hmaps
    have du : ContinuousOn (fun z => fderiv ℝ u z) (Metric.ball 0 R) := hud.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (le_refl 1)
    have dfu : ContinuousOn (fun z => fderiv ℝ (f ∘ u) z) (Metric.ball 0 R) := hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (le_refl 1)
    have ep : ContinuousOn (fun z => ω (u z) (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)) (Metric.ball 0 R) :=
      ((hω.comp hud.continuousOn hmaps).clm_apply (du.clm_apply continuousOn_const)).clm_apply (du.clm_apply continuousOn_const)
    have eq : ContinuousOn (fun z => η (f (u z)) (fderiv ℝ (f ∘ u) z 1) (fderiv ℝ (f ∘ u) z Complex.I)) (Metric.ball 0 R) :=
      ((hη.comp (hcd.continuousOn) (hf.comp hmaps)).clm_apply (dfu.clm_apply continuousOn_const)).clm_apply (dfu.clm_apply continuousOn_const)
    constructor
    · simpa [rot, hu, hv, he, hcomp] using hk 0 hz 1
    · simpa [hu, hv, he, hcomp] using (center_eq _ _ hR ep eq ha).symm
  have hb (v w : E) : η (f x) (A v) (A (J x w)) = ω x v (J x w) := by
    have h := (hdiag (v + w)).2
    simp only [map_add, ContinuousLinearMap.add_apply] at h
    have hh : η (f x) (A v) (A (J x w)) = η (f x) (A w) (A (J x v)) := by
      rw [(hdiag w).1, (hdiag v).1]; exact ht _ (hf hx) _ _
    linarith [hh, hs x hx v w, (hdiag v).2, (hdiag w).2]
  intro v w
  simpa [map_neg, hJ x hx w] using hb v (-(J x w))
