import OMAStatements.S_mo_354122
import Mathlib

open OMA.S_mo_354122 Complex

private noncomputable def p (x : V) : ℂ := exp ((Real.pi * I) * (x.1.re : ℂ))
private lemma transP (x : V) (a b c d : ℤ) : p (x + shift a b c d) = p x * exp ((Real.pi * I) * a) := by
  unfold p
  rw [← exp_add]
  congr 1
  simp [shift, mul_add]

private lemma normP (x : V) : ‖p x‖ = 1 := by simp [p, norm_exp, mul_re, mul_im]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354122.main) := by
  intro h
  obtain ⟨g,hg,hn,hper,hh⟩ := h p (by
    apply ContDiff.cexp
    apply ContDiff.mul contDiff_const
    exact ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_fst)) (fun x => exp_ne_zero _) (by
    intro a b c d
    convert (differentiable_const (𝕜 := ℂ) (c := exp ((Real.pi * I) * a)) : Differentiable ℂ (fun _ : V => _)) using 1
    ext x
    rw [transP]
    field_simp [p,exp_ne_zero])
  let f : ℂ → ℂ := fun z => g (z,0) / p (z,0)
  have hf : Differentiable ℂ f := hh.comp (differentiable_id.prodMk (differentiable_const 0))
  have hc : Continuous g := hg.continuous
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 2).bddAbove_image (f := fun z : ℂ => ‖g (z,0)‖) (by apply Continuous.continuousOn; fun_prop)
  have hb : Bornology.IsBounded (Set.range f) := by
    apply (Metric.isBounded_iff_subset_closedBall (0:ℂ)).2
    refine ⟨M, ?_⟩
    rintro _ ⟨z,rfl⟩
    let a := ⌊z.re⌋
    let b := ⌊z.im⌋
    let w := z - ((a : ℂ) + b * I)
    have hw : w ∈ Metric.closedBall (0:ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      have hr : w.re = Int.fract z.re := by simp [w,a,b]
      have hi : w.im = Int.fract z.im := by simp [w,a,b]
      rw [hr,hi,abs_of_nonneg (Int.fract_nonneg _),abs_of_nonneg (Int.fract_nonneg _)]
      linarith [Int.fract_lt_one z.re, Int.fract_lt_one z.im]
    have he : (w, (0:ℂ)) + shift a b 0 0 = (z,0) := by ext <;> simp [w,shift]
    have hval := hper (w,0) a b 0 0
    rw [he] at hval
    simpa [Metric.mem_closedBall,dist_zero_right,f,norm_div,normP,hval] using (hM (Set.mem_image_of_mem _ hw))
  have he := hf.apply_eq_apply_of_bounded hb 1 0
  have hp1 := hper (0,0) 1 0 0 0
  simp [shift] at hp1
  simp [f,p,exp_pi_mul_I,hp1] at he
  exact hn (0,0) (by linear_combination -(1/2 : ℂ) * he)
