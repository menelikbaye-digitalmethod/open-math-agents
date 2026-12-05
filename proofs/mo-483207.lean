import OMAStatements.S_mo_483207
import Mathlib

namespace OMA.P483207
open OMA.S_mo_483207 MeasureTheory

/-- The segment integral. -/
noncomputable def F (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) * f ((t : ℂ) * z))

lemma F_hasDerivAt (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (F f) (Complex.exp z * f z) z := by
  have hg : Differentiable ℂ (fun w : ℂ => Complex.exp w * f w) :=
    Complex.differentiable_exp.mul hf
  obtain ⟨G, hG⟩ := hg.isExactOn_univ
  have key : ∀ w : ℂ, F f w = G w - G 0 := by
    intro w
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G ((t : ℂ) * w))
        (w * (Complex.exp ((t : ℂ) * w) * f ((t : ℂ) * w))) t := by
      intro t _
      have h1 := hG ((t : ℂ) * w) (Set.mem_univ _)
      have h2 : HasDerivAt (fun u : ℂ => u * w) w (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const w
      have h3 : HasDerivAt (fun u : ℂ => G (u * w))
          ((Complex.exp ((t : ℂ) * w) * f ((t : ℂ) * w)) * w) (t : ℂ) :=
        HasDerivAt.comp (t : ℂ) (h := fun u : ℂ => u * w) (h₂ := G) h1 h2
      have h4 := h3.comp_ofReal
      convert h4 using 1
      ring
    have hint : IntervalIntegrable (fun t : ℝ =>
        w * (Complex.exp ((t : ℂ) * w) * f ((t : ℂ) * w))) volume 0 1 := by
      apply Continuous.intervalIntegrable
      have := hf.continuous
      fun_prop
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa [F] using this
  have h5 : HasDerivAt (fun w => G w - G 0) (Complex.exp z * f z) z :=
    (hG z (Set.mem_univ _)).sub_const (G 0)
  have e : F f = fun w => G w - G 0 := funext key
  rw [e]
  exact h5

lemma F_add (f g : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g) (z : ℂ) :
    F (fun w => f w + g w) z = F f z + F g z := by
  unfold F
  rw [← intervalIntegral.integral_add]
  · congr 1
    ext t
    ring
  · apply Continuous.intervalIntegrable
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop

lemma F_smul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    F (fun w => c * f w) z = c * F f z := by
  unfold F
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext t
  ring

lemma R_hasDerivAt (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (fun w => Complex.exp (-w) * F f w)
      (-Complex.exp (-z) * F f z + Complex.exp (-z) * (Complex.exp z * f z)) z := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-z)) z := by
    have h0 : HasDerivAt (fun w : ℂ => -w) (-1) z := hasDerivAt_neg z
    have h00 := h0.cexp
    rw [mul_neg, mul_one] at h00
    exact h00
  exact h1.mul (F_hasDerivAt f hf z)

noncomputable def Rfun (f : entire) : entire :=
  ⟨⟨fun z => Complex.exp (-z) * F (fun w => f.1 w) z,
    Differentiable.continuous (𝕜 := ℂ)
      (fun z => (R_hasDerivAt (fun w => f.1 w) f.2 z).differentiableAt)⟩,
    fun z => (R_hasDerivAt (fun w => f.1 w) f.2 z).differentiableAt⟩

lemma Rfun_apply (f : entire) (z : ℂ) :
    (Rfun f).1 z = Complex.exp (-z) * F (fun w => f.1 w) z := rfl

noncomputable def Rlin : entire →ₗ[ℂ] entire where
  toFun := Rfun
  map_add' := by
    intro f g
    apply Subtype.ext
    ext z
    change Complex.exp (-z) * F (fun w => f.1 w + g.1 w) z =
      Complex.exp (-z) * F (fun w => f.1 w) z + Complex.exp (-z) * F (fun w => g.1 w) z
    rw [F_add _ _ f.1.continuous g.1.continuous]
    ring
  map_smul' := by
    intro c f
    apply Subtype.ext
    ext z
    change Complex.exp (-z) * F (fun w => c * f.1 w) z =
      c * (Complex.exp (-z) * F (fun w => f.1 w) z)
    rw [F_smul]
    ring

lemma Rlin_cont : Continuous Rlin := by
  apply continuous_induced_rng.2
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : entire × ℂ => Complex.exp (-p.2) * F (fun w => p.1.1 w) p.2)
  have hev : Continuous (fun q : (entire × ℂ) × ℝ => q.1.1.1 ((q.2 : ℂ) * q.1.2)) := by
    have h1 : Continuous (fun q : (entire × ℂ) × ℝ =>
        ((q.1.1.1 : C(ℂ, ℂ)), (q.2 : ℂ) * q.1.2)) := by
      apply Continuous.prodMk
      · exact continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      · fun_prop
    exact continuous_eval.comp h1
  have hF : Continuous (fun p : entire × ℂ => F (fun w => p.1.1 w) p.2) := by
    unfold F
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun q : (entire × ℂ) × ℝ =>
      q.1.2 * (Complex.exp ((q.2 : ℂ) * q.1.2) * q.1.1.1 ((q.2 : ℂ) * q.1.2)))
    fun_prop
  fun_prop

end OMA.P483207

open OMA.S_mo_483207 OMA.P483207 in
theorem OMA.solution : type_of% @OMA.S_mo_483207.main := by
  refine ⟨⟨Rlin, Rlin_cont⟩, fun f z => ⟨rfl, ?_⟩⟩
  have h := R_hasDerivAt (fun w => f.1 w) f.2 z
  have hd : deriv (fun w : ℂ => ((⟨Rlin, Rlin_cont⟩ : entire →L[ℂ] entire) f).1 w) z =
      -Complex.exp (-z) * F (fun w => f.1 w) z +
        Complex.exp (-z) * (Complex.exp z * f.1 z) := h.deriv
  rw [hd]
  change Complex.exp (-z) * F (fun w => f.1 w) z + _ = _
  have hexp : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (f.1 z) * hexp
