import OMAStatements.S_mo_282048
import Mathlib
open Set Metric OMA.S_mo_282048

theorem OMA.solution : type_of% @OMA.S_mo_282048.main := by
 intro d hd Ω R ho hc hR hb hi x hx
 have hxc := frontier_subset_closure hx
 have xr : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using (closure_minimal hb isClosed_closedBall hxc)
 have hn := Metric.ball_mem_nhds (0 : E d) (by norm_num : (0:ℝ)<1)
 have hN := Filter.mem_of_superset hn hi
 have ga := gauge_add_le hc (absorbent_nhds_zero hN)
 have small (v : E d) : gauge Ω v ≤ ‖v‖ := by simpa [gauge_ball, zero_le_one] using (gauge_mono (absorbent_nhds_zero hn) hi v)
 have eqv (v : E d) := @gauge_eq_one_iff_mem_frontier _ _ _ Ω v _ _ _ hc hN
 have gx := (eqv x).2 hx
 refine ⟨convexHull_min (union_subset (singleton_subset_iff.mpr hxc) (hi.trans subset_closure)) hc.closure, ?_, ?_⟩
 · intro u hu hn' ha
   refine ⟨-inner ℝ x u, neg_pos.mpr hn', subset_convexHull ℝ _ (Or.inr ?_)⟩
   rw [mem_ball, dist_zero_right]
   have hh : ‖x‖^2 / R^2 ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)
   have he := norm_add_sq_real x ((-inner ℝ x u) • u)
   rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (neg_pos.mpr hn'), hu] at he
   nlinarith
 · have ex (z : E d) (hz : ‖z‖ < 1/2) : ∃ t ∈ Icc (0:ℝ) 2, gauge Ω (z+t • x) = 1 := by
     let F := fun t : ℝ => gauge Ω (z+t • x)
     have hF : Continuous F := (continuous_gauge hc hN).comp (by fun_prop : Continuous (fun t : ℝ => z+t • x))
     apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) hF.continuousOn
     constructor
     · simpa [F] using (show gauge Ω z ≤ 1 by linarith [small z])
     · have hh := ga (z+(2:ℝ) • x) (-z)
       rw [add_right_comm, add_neg_cancel, zero_add, gauge_smul_of_nonneg (by norm_num : (0:ℝ)≤2), gx, smul_eq_mul] at hh
       have hh' := small (-z)
       rw [norm_neg] at hh'
       dsimp [F]; linarith
   classical
   let f := fun z : E d => if h : ‖z‖ < 1/2 then (ex z h).choose else 0
   have spec (z : E d) (hz : ‖z‖ < 1/2) : f z ∈ Icc (0:ℝ) 2 ∧ gauge Ω (z+f z • x) = 1 := by
     dsimp [f]
     rw [dif_pos hz]
     exact (ex z hz).choose_spec
   have cmp (z w : E d) (t s : ℝ) (hz : ‖z‖ < 1/2) (ht : t ≤ 2) (hs : 0 ≤ s) (hst : s ≤ t) (gz : gauge Ω (z+t • x) = 1) (gw : gauge Ω (w+s • x) = 1) : t-s ≤ 4*‖z-w‖ := by
     by_cases h : s=t
     · simp [h, norm_nonneg]
     have tp : 0<t := lt_of_le_of_lt hs (lt_of_le_of_ne hst h)
     let a := s/t
     have ha : 0 ≤ a := div_nonneg hs tp.le
     have ha' : a ≤ 1 := (div_le_one tp).2 hst
     have hat : a*t=s := div_mul_cancel₀ _ (ne_of_gt tp)
     have id : a • (z+t • x) + ((w-z)+(1-a) • z) = w+s • x := by rw [smul_add, smul_smul, hat, sub_smul, one_smul]; abel
     have hh := ga (a • (z+t • x)) ((w-z)+(1-a) • z)
     rw [id, gw, gauge_smul_of_nonneg ha, gz, smul_eq_mul, mul_one] at hh
     have h1 := small ((w-z)+(1-a) • z)
     have h2 := norm_add_le (w-z) ((1-a) • z)
     rw [norm_sub_rev w z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ha')] at h2
     have h3 : 1-a ≤ 2*‖z-w‖ := by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hz.le)]
     nlinarith [mul_le_mul_of_nonneg_right h3 tp.le, mul_nonneg (norm_nonneg (z-w)) (sub_nonneg.mpr ht)]
   refine ⟨f, ?_, ?_⟩
   · intro z hz _ t ht ht'
     obtain ⟨⟨h0,h2⟩,hg⟩ := spec z hz
     rw [← eqv]; constructor
     · intro h
       rcases le_total t (f z) with hh|hh
       · have H := cmp z z _ _ hz h2 ht hh hg h; simp at H; linarith
       · have H := cmp z z _ _ hz ht' h0 hh h hg; simp at H; linarith
     · rintro rfl; exact hg
   · intro z w hz hw _ _
     obtain ⟨⟨az,bz⟩,gz⟩ := spec z hz
     obtain ⟨⟨aw,bw⟩,gw⟩ := spec w hw
     have H : |f z-f w| ≤ 4*‖z-w‖ := by
       rcases le_total (f w) (f z) with hh|hh
       · rw [abs_of_nonneg (sub_nonneg.mpr hh)]; exact cmp z w _ _ hz bz aw hh gz gw
       · rw [abs_of_nonpos (sub_nonpos.mpr hh), neg_sub, norm_sub_rev]; exact cmp w z _ _ hw bw az hh gw gz
     nlinarith [mul_le_mul_of_nonneg_right H (norm_nonneg x), mul_nonneg (norm_nonneg (z-w)) (sub_nonneg.mpr xr)]
