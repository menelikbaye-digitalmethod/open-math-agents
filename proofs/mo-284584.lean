import OMAStatements.S_mo_284584
import Mathlib
open Set Filter MeasureTheory
open scoped Topology ContDiff
private noncomputable def phase (t : ℝ) := (t ^ 2)⁻¹
private noncomputable def x (t : ℝ) := t * Real.cos (phase t)
private noncomputable def y (t : ℝ) := t * Real.sin (phase t)
private theorem dp {t : ℝ} (ht : t ≠ 0) : HasDerivAt phase (-(2*t)/(t^2)^2) t := by
 unfold phase
 convert ((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 ht) using 1 <;> first | rfl | simp [id_eq, Pi.pow_apply]
private theorem dx {t : ℝ} (ht : t ≠ 0) : HasDerivAt x (1 * Real.cos (phase t) + t * (-Real.sin (phase t) * (-(2*t)/(t^2)^2))) t :=
 (hasDerivAt_id t).mul (dp ht).cos
private theorem dy {t : ℝ} (ht : t ≠ 0) : HasDerivAt y (1 * Real.sin (phase t) + t * (Real.cos (phase t) * (-(2*t)/(t^2)^2))) t :=
 (hasDerivAt_id t).mul (dp ht).sin
private theorem pull {t : ℝ} (ht : t ≠ 0) : x t * deriv y t - y t * deriv x t = -2 / t := by
 rw [(dx ht).deriv, (dy ht).deriv]
 unfold x y
 field_simp
 nlinarith [Real.sin_sq_add_cos_sq (phase t)]
private theorem smoothPhase : ContDiffOn ℝ ∞ phase (Ioc 0 1) := by
 exact (contDiffOn_id.pow 2).inv (fun t ht => pow_ne_zero 2 (ne_of_gt ht.1))
private theorem cx : Continuous x := by
 rw [continuous_iff_continuousAt]
 intro t
 by_cases ht : t = 0
 · subst t
   rw [Metric.continuousAt_iff]
   intro ε he
   refine ⟨ε, he, fun s hs => ?_⟩
   simp only [x, zero_mul, Real.dist_eq, sub_zero] at *
   exact lt_of_le_of_lt (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (phase s)) (abs_nonneg s)) hs
 · exact (dx ht).continuousAt
private theorem cy : Continuous y := by
 rw [continuous_iff_continuousAt]
 intro t
 by_cases ht : t = 0
 · subst t
   rw [Metric.continuousAt_iff]
   intro ε he
   refine ⟨ε, he, fun s hs => ?_⟩
   simp only [y, zero_mul, Real.dist_eq, sub_zero] at *
   exact lt_of_le_of_lt (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (phase s)) (abs_nonneg s)) hs
 · exact (dy ht).continuousAt
theorem OMA.solution : type_of% @OMA.S_mo_284584.main := by
 constructor
 · intro b hc hi t ht U hU htu
   have hk : IsCompact (Icc (0:ℝ) 1 \ U) := isCompact_Icc.diff hU
   have hk' := (hk.image_of_continuousOn (hc.mono sdiff_subset)).isClosed
   have hnot : b t ∉ b '' (Icc (0:ℝ) 1 \ U) := by
     rintro ⟨s, hs, he⟩
     exact hs.2 ((hi hs.1 ht he).symm ▸ htu)
   obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hk'.isOpen_compl (b t) hnot
   exact ⟨r, hr, fun s hs hm => by by_contra hn; exact hsub hm ⟨s, ⟨hs, hn⟩, rfl⟩⟩
 refine ⟨x, y, (continuous_id.prodMk (cx.prodMk cy)).continuousOn, (fun a _ b _ hab => congrArg Prod.fst hab), contDiffOn_id.mul (Real.contDiff_cos.comp_contDiffOn smoothPhase), contDiffOn_id.mul (Real.contDiff_sin.comp_contDiffOn smoothPhase), ?_⟩
 rintro ⟨L, hL⟩
 have heq : (fun a : ℝ => ∫ t in a..1, x t * deriv y t - y t * deriv x t) =ᶠ[nhdsWithin 0 (Ioi 0)] (fun a => 2 * Real.log a) := by
   filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
   calc
     _ = ∫ t in a..1, (-2 : ℝ) * t⁻¹ := by
       apply intervalIntegral.integral_congr
       intro t ht
       rw [uIcc_of_le ha.2] at ht
       exact (pull (ne_of_gt (ha.1.trans_le ht.1))).trans (div_eq_mul_inv ..)
     _ = 2 * Real.log a := by
       rw [intervalIntegral.integral_const_mul, integral_inv (by rw [uIcc_of_le ha.2]; exact fun h => (not_le_of_gt ha.1) h.1)]
       rw [div_eq_mul_inv, one_mul, Real.log_inv]
       ring
 have hl := hL.congr' heq
 have hneg : Tendsto (fun a : ℝ => 2 * Real.log a) (nhdsWithin 0 (Ioi 0)) atBot :=
   Tendsto.const_mul_atBot (by norm_num) Real.tendsto_log_nhdsGT_zero
 have h1 := hl.eventually (lt_mem_nhds (show L-1 < L by linarith))
 have h2 := hneg.eventually (eventually_lt_atBot (L-1))
 obtain ⟨a, ha, hb⟩ := (h1.and h2).exists
 exact (not_lt_of_ge ha.le) hb
