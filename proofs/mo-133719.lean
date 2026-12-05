import OMAStatements.S_mo_133719

open scoped ContDiff Manifold Topology
open Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_133719.main := by
  let y : Circle → ℝ := fun z => (z : ℂ).im
  let P : Set Circle := {z | 0 < y z}
  let N : Set Circle := {z | y z < 0}
  have hy : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ y := by
    letI := finrank_real_complex_fact'
    exact Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
  have hP : IsOpen P := isOpen_lt continuous_const hy.continuous
  have hN : IsOpen N := isOpen_lt hy.continuous continuous_const
  refine ⟨P ∪ N, fun z => |y z|, hP.union hN, ?_, hy.continuous.abs, ?_⟩
  · have hp : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z => |y z|) P :=
      hy.contMDiffOn.congr fun _ hz => abs_of_pos hz
    have hn : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z => |y z|) N :=
      hy.neg.contMDiffOn.congr fun _ hz => abs_of_neg hz
    exact hp.union_of_isOpen hn hP hN
  · rintro ⟨g, hg, heq⟩
    let p : ℝ → Circle := fun t => Circle.exp (Real.arcsin t)
    have him (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : y (p t) = t := by
      simpa [y, p, Circle.coe_exp, Complex.exp_im] using Real.sin_arcsin' ht
    have hpcont : Continuous p := Circle.exp.continuous.comp Real.continuous_arcsin
    have hzero : p 0 ∈ closure (P ∪ N) := by
      apply closure_mono (t := P ∪ N) _ (mem_closure_image hpcont.continuousAt
        (s := Ioo (0 : ℝ) 1) (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩))
      rintro _ ⟨t, ht, rfl⟩
      apply Or.inl
      change 0 < y (p t)
      rw [him t ⟨by linarith [ht.1], ht.2.le⟩]
      exact ht.1
    have he : (fun t : ℝ => |t|) =ᶠ[𝓝 0] (g ∘ p) := by
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)] with t ht
      have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      have hm : p t ∈ closure (P ∪ N) := by
        rcases lt_trichotomy t 0 with h | rfl | h
        · exact subset_closure (Or.inr (show y (p t) < 0 by rwa [him t ht']))
        · exact hzero
        · exact subset_closure (Or.inl (show 0 < y (p t) by rwa [him t ht']))
      simpa only [Function.comp_apply, him t ht'] using (heq hm).symm
    have hd : DifferentiableAt ℝ (g ∘ p) 0 := by
      have hA : ContDiffAt ℝ ∞ Real.arcsin 0 :=
        Real.contDiffAt_arcsin (by norm_num) (by norm_num)
      have hG : ContDiff ℝ ∞ (g ∘ Circle.exp) :=
        contMDiff_iff_contDiff.mp (hg.comp contMDiff_circleExp)
      exact (hG.contDiffAt.comp 0 hA).differentiableAt (by simp)
    exact not_differentiableAt_abs_zero (hd.congr_of_eventuallyEq he)
