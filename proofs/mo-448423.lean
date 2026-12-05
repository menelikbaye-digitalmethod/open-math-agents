import OMAStatements.S_mo_448423
import Mathlib
open OMA.S_mo_448423
open scoped ContDiff
private noncomputable def a (p : X) : ℂ := (p.1.re ^ 2 + p.1.im ^ 2 - 1 : ℝ) + (p.2 : ℂ) * Complex.I
private noncomputable def F (p : X) : Y := (p.1 * p.1, a p * p.1, p.2)
private lemma az (p : X) : a p = 0 ↔ locus p := by
  have hn := Complex.sq_norm p.1
  rw [Complex.normSq_apply] at hn
  simp only [a, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, neg_zero, add_zero, zero_add, locus]
  constructor <;> rintro ⟨h,t⟩ <;> refine ⟨?_,t⟩ <;> nlinarith [norm_nonneg p.1]
private lemma fibers (p q : X) : F p = F q ↔ p = q ∨ locus p ∧ q = antip p := by
  rcases p with ⟨z,t⟩; rcases q with ⟨w,s⟩
  simp only [F, Prod.mk.injEq]
  constructor
  · rintro ⟨h,h',rfl⟩
    have hh : (z-w)*(z+w)=0 := by linear_combination h
    rcases mul_eq_zero.mp hh with h1|h1
    · exact Or.inl ⟨sub_eq_zero.mp h1,rfl⟩
    · have hw : w = -z := by linear_combination h1
      subst w
      have ha : a (-z,t) = a (z,t) := by simp [a]
      rw [ha, mul_neg] at h'
      have h0 : a (z,t)*z=0 := by linear_combination h'/2
      rcases mul_eq_zero.mp h0 with hh|hh
      · exact Or.inr ⟨(az _).mp hh,rfl⟩
      · simp [hh]
  · rintro (⟨rfl,rfl⟩|⟨hl,h⟩)
    · simp
    · have hw := congrArg Prod.fst h; have ht := congrArg Prod.snd h
      change w = -z at hw; change s=t at ht; subst w; subst s
      have ha := (az _).mpr hl
      have hb : a (-z,t) = a (z,t) := by simp [a]
      simp [ha,hb]
theorem OMA.solution : type_of% @OMA.S_mo_448423.main := by
  have sa : ContDiff ℝ ∞ a := by
    change ContDiff ℝ _ (fun x : X => Complex.ofRealCLM ((Complex.reCLM x.1)^2 + (Complex.imCLM x.1)^2 - 1) + Complex.ofRealCLM x.2 * Complex.I)
    fun_prop
  refine ⟨F, by unfold F; fun_prop, ?_, fibers, ?_⟩
  · intro p
    have da := (sa.differentiable (by simp)).differentiableAt (x := p)
    have dz := (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt (x := p)
    have dt := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt (x := p)
    have df := (dz.mul dz).prodMk ((da.hasFDerivAt.mul dz).prodMk dt)
    rw [show fderiv ℝ F p = _ from df.fderiv]
    intro u v huv
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg (fun y : Y => y.2.1) huv
    have h3 := congrArg (fun y : Y => y.2.2) huv
    simp at h1 h2 h3
    refine Prod.ext ?_ h3
    by_cases hz : p.1 = 0
    · have ha : a p ≠ 0 := by intro h; have := ((az p).mp h).1; simp [hz] at this
      simpa [hz,ha] using h2
    · apply mul_left_cancel₀ hz
      linear_combination h1/2
  · intro g hg hinj
    let c : ℝ → X := fun t => (Complex.exp (t * Complex.I),0)
    let h := fun t => g (c t) - g (antip (c t))
    have hh : Continuous h := by unfold h antip; fun_prop
    have he : c Real.pi = antip (c 0) := by simp [c,antip,Complex.exp_pi_mul_I]
    have he' : antip (c Real.pi) = c 0 := by rw [he]; simp [antip]
    have hs : h Real.pi = -h 0 := by unfold h; rw [he',he,neg_sub]
    have hz : ∃ t, h t = 0 := by
      rcases le_total (h 0) 0 with hn|hn
      · obtain ⟨t,_,ht⟩ := intermediate_value_Icc Real.pi_pos.le hh.continuousOn (show (0:ℝ) ∈ Set.Icc (h 0) (h Real.pi) from ⟨hn,by linarith⟩); exact ⟨t,ht⟩
      · obtain ⟨t,_,ht⟩ := intermediate_value_Icc' Real.pi_pos.le hh.continuousOn (show (0:ℝ) ∈ Set.Icc (h Real.pi) (h 0) from ⟨by linarith,hn⟩); exact ⟨t,ht⟩
    obtain ⟨t,ht⟩ := hz
    have hl : locus (c t) := by simp [locus,c,Complex.norm_exp]
    have eq := hinj (Prod.ext ((fibers _ _).mpr (Or.inr ⟨hl,rfl⟩)) (sub_eq_zero.mp ht))
    have eq' := congrArg Prod.fst eq
    change (c t).1 = -(c t).1 at eq'
    have z : (c t).1 = 0 := by linear_combination eq'/2
    simpa [z] using hl.1
