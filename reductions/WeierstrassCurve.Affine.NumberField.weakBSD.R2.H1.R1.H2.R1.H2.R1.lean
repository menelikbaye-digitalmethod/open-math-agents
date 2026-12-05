import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1

/-! # Central odd derivatives determine the Fourier reflection

At unit scale the first hypothesis asks for an entire extension of the real
Fourier transform. Remove its zero of order r at the origin and call the
remaining factor F. After removing the linear imaginary part of its logarithm,
the second hypothesis asks for vanishing of the odd derivatives of orders
at least three. It contains neither an unknown scale nor an unknown sign.

The arithmetic coefficients are real. Hermitian symmetry therefore makes the
first centered derivative vanish as well. The identity theorem recovers global
evenness. Restoring the removed factors gives the sign (-1)^r and the explicit
positive scale exp(-Im(F'(0)/F(0))/(2π)).

The unit-scale Fourier transformation is adapted from @theopavlove's desk
notes #637321 and #637343. Credit for this reduction: @Cameron-Lyons.
-/
-- uses note #637321
-- uses note #637343
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1
open Filter MeasureTheory
open scoped FourierTransform Real RealInnerProductSpace ComplexConjugate Topology

private theorem choose_scale (u : ℝ → ℂ) :
    let p := fun c t : ℝ => (Real.exp t : ℂ) * u (c * Real.exp t)
    let phase := fun a y : ℝ => Complex.exp ((↑(2 * Real.pi * a * y) : ℂ) * Complex.I)
    (Integrable (p 1) → ∃ (a : ℝ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧
      ∀ y, 𝓕 (p 1) (-y) = ε * phase a y * 𝓕 (p 1) y) →
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ y, 𝓕 (p c) (-y) = ε * 𝓕 (p c) y := by
  intro p phase phase_exists
  have profile_shift {c : ℝ} (hc : 0 < c) :
      p c = (c : ℂ)⁻¹ • (p 1 ∘ (fun t : ℝ => t + Real.log c)) := by
    ext t
    simp only [p, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Real.exp_add, Real.exp_log hc,
      one_mul, Complex.ofReal_mul]
    rw [mul_comm (Real.exp t) c]
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne']

  have fourier_shift (f : ℝ → ℂ) (a y : ℝ) :
      𝓕 (f ∘ (fun t : ℝ => t + a)) y = phase a y * 𝓕 f y := by
    have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ ℝ) f a) y
    have hv (v : ℝ) : (innerₗ ℝ) v y = v * y := Real.inner_apply v y
    simpa only [phase, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, hv, Real.inner_apply,
      mul_assoc, Real.fourier_eq, VectorFourier.fourierIntegral] using h

  have fourier_scaled {c : ℝ} (hc : 0 < c) (y : ℝ) :
      𝓕 (p c) y = (c : ℂ)⁻¹ * (phase (Real.log c) y * 𝓕 (p 1) y) := by
    rw [profile_shift hc]
    have h : 𝓕 ((c : ℂ)⁻¹ • (p 1 ∘ (fun t : ℝ => t + Real.log c))) =
        (c : ℂ)⁻¹ • 𝓕 (p 1 ∘ (fun t : ℝ => t + Real.log c)) :=
      VectorFourier.fourierIntegral_const_smul _ _ _ _ _
    rw [h, Pi.smul_apply, smul_eq_mul, fourier_shift]

  have phase_mul (a y : ℝ) : phase a (-y) * phase (2 * a) y = phase a y := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  by_cases hi : Integrable (p 1)
  · obtain ⟨a,ε,sign,h⟩ := phase_exists hi
    let c := Real.exp (a/2)
    have hc : 0 < c := Real.exp_pos _
    have e : a = 2*Real.log c := by dsimp [c]; rw [Real.log_exp]; ring
    refine ⟨c,hc,ε,sign,fun y => ?_⟩
    rw [fourier_scaled hc,fourier_scaled hc,h y,e,← phase_mul (Real.log c) y]
    ring
  · have z (y : ℝ) : 𝓕 (p 1) y = 0 := by
      rw [Real.fourier_eq]
      exact integral_undef (fun h => hi ((Real.fourierIntegral_convergent_iff y).mp h))
    exact ⟨1,zero_lt_one,1,Or.inl rfl,fun y => by simp [z]⟩

private theorem regular_factor (H : ℂ → ℂ) (entire : ∀ z, AnalyticAt ℂ H z) :
    H = 0 ∨ ∃ r : ℕ, ∃ F : ℂ → ℂ, (∀ z, AnalyticAt ℂ F z) ∧ F 0 ≠ 0 ∧
      ∀ z, H z = z^r * F z := by
  classical
  by_cases zero : ∀ᶠ z in 𝓝 (0:ℂ), H z = 0
  · exact Or.inl (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => entire z)
      (fun _ _ => analyticAt_const) zero)
  obtain ⟨r,g,hg,g0,matchg⟩ := (entire 0).exists_eventuallyEq_pow_smul_nonzero_iff.mpr zero
  simp only [sub_zero,smul_eq_mul] at matchg
  let F : ℂ → ℂ := fun z => if z=0 then g 0 else H z / z^r
  have hgF : g =ᶠ[𝓝 0] F := by
    filter_upwards [matchg] with z hz
    by_cases h : z = 0
    · simp [F,h]
    · simp [F,h,hz,pow_ne_zero _ h]
  refine Or.inr ⟨r,F,fun z => ?_,by simpa [F] using g0,fun z => ?_⟩
  · by_cases h : z=0
    · subst z; exact hg.congr hgF
    · have here : (fun t : ℂ => H t / t^r) =ᶠ[𝓝 z] F := by
        filter_upwards [eventually_ne_nhds h] with t ht
        simp [F,ht]
      exact ((entire z).div (analyticAt_id.pow r) (pow_ne_zero _ h)).congr here
  · by_cases h : z=0
    · subst z; simpa [F] using matchg.self_of_nhds
    · simp only [F,if_neg h]; field_simp [h]

private theorem even_of_odd_jets {F : ℂ → ℂ} (entire : ∀ z, AnalyticAt ℂ F z)
    (jets : ∀ k : ℕ, Odd k → iteratedDeriv k F 0 = 0) :
    ∀ z, F (-z) = F z := by
  let R := fun z : ℂ => F (-z)
  have ar (z : ℂ) : AnalyticAt ℂ R z := (entire _).comp (by fun_prop : AnalyticAt ℂ (fun t : ℂ => -t) z)
  have az : AnalyticAt ℂ (R-F) 0 := (ar 0).sub (entire 0)
  have top : analyticOrderAt (R-F) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero az).mpr
    intro k _
    rw [iteratedDeriv_sub (ar 0).contDiffAt (entire 0).contDiffAt]
    change iteratedDeriv k (fun z : ℂ => F (-z)) 0 - iteratedDeriv k F 0 = 0
    rw [iteratedDeriv_comp_neg,neg_zero,smul_eq_mul]
    rcases Nat.even_or_odd k with h | h
    · simp [h.neg_one_pow]
    · simp [jets k h]
  have germ : R =ᶠ[𝓝 0] F := (analyticOrderAt_eq_top.mp top).mono (fun z h => sub_eq_zero.mp h)
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => ar z) (fun z _ => entire z) germ)

private theorem hermitian {f : ℝ → ℂ} (realval : ∀ t, conj (f t) = f t) (y : ℝ) :
    𝓕 f (-y) = conj (𝓕 f y) := by
  rw [Real.fourier_eq',Real.fourier_eq',←integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul,inner_neg_right,map_mul,realval,←Complex.exp_conj,
    Complex.conj_I,Complex.conj_ofReal]
  congr 2
  push_cast
  ring

private theorem slope_re_zero (G : ℝ → ℂ) (r : ℕ) (F : ℂ → ℂ) (_u : F 0 ≠ 0)
    (sm : DifferentiableAt ℂ F 0) (model : ∀ y : ℝ, G y = (y:ℂ)^r * F y)
    (herm : ∀ y, G (-y) = conj (G y)) : (deriv F 0 / F 0).re = 0 := by
  have evenN (y : ℝ) : ‖F (-(y:ℂ))‖ = ‖F (y:ℂ)‖ := by
    by_cases z : y = 0
    · simp [z]
    have h := congrArg (fun x : ℂ => ‖x‖) (herm y)
    rw [model,model,Complex.ofReal_neg,Complex.norm_conj,norm_mul,norm_mul,norm_pow,norm_pow,norm_neg] at h
    exact mul_left_cancel₀ (pow_ne_zero r (norm_ne_zero_iff.mpr (by exact_mod_cast z))) h
  let s := fun t : ℝ => ‖F (t:ℂ)‖^2
  let d := 2 * inner ℝ (F 0) (deriv F 0)
  have hC : HasDerivAt F (deriv F 0) ((0:ℝ):ℂ) := by simpa using sm.hasDerivAt
  have ds : HasDerivAt s d 0 := by simpa [s,d] using hC.comp_ofReal.norm_sq
  have dm : HasDerivAt s d (-(0:ℝ)) := by simpa using ds
  have negs : (s ∘ Neg.neg) = s := funext (fun t => by simp [s,evenN])
  have dn := dm.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  rw [negs] at dn
  have z := ds.unique dn
  dsimp [d] at z
  change 2*(deriv F 0 * conj (F 0)).re = _ at z
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im, mul_neg,sub_neg_eq_add] at z
  rw [Complex.div_re,←add_div]
  apply div_eq_zero_iff.mpr
  left
  linarith

private theorem exact_phase (G : ℝ → ℂ) (r : ℕ) (F : ℂ → ℂ)
    (entire : ∀ z, AnalyticAt ℂ F z) (u : F 0 ≠ 0)
    (model : ∀ y : ℝ, G y = (y:ℂ)^r * F y) (herm : ∀ y, G (-y) = conj (G y)) :
    let b := (deriv F 0 / F 0).im
    let w := (b : ℂ) * Complex.I
    let J := fun z : ℂ => Complex.exp (-w*z) * F z
    (∀ k : ℕ, 3 ≤ k → Odd k → iteratedDeriv k J 0 = 0) →
    ∃ (a : ℝ) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧
      ∀ y : ℝ, G (-y) = ε * Complex.exp ((↑(2*Real.pi*a*y) : ℂ)*Complex.I) * G y := by
  intro b w J test
  have pure := slope_re_zero G r F u (entire 0).differentiableAt model herm
  have first : iteratedDeriv 1 J 0 = 0 := by
    have hw : w = deriv F 0 / F 0 := by
      have h := Complex.re_add_im (deriv F 0 / F 0)
      simpa [w,b,pure] using h
    have de := (((hasDerivAt_id (0:ℂ)).const_mul (-w)).cexp).mul (entire 0).differentiableAt.hasDerivAt
    have e : deriv J 0 = -w * F 0 + deriv F 0 := by
      change deriv ((fun z : ℂ => Complex.exp (-w*z))*F) 0 = _
      simpa using de.deriv
    rw [iteratedDeriv_one,e,hw]; field_simp [u] <;> ring
  have aj (z : ℂ) : AnalyticAt ℂ J z := by
    unfold J; exact AnalyticAt.mul (by fun_prop) (entire z)
  have ev := even_of_odd_jets aj (fun k hk => by
    by_cases h : 3 ≤ k
    · exact test k h hk
    · obtain ⟨j,hj⟩ := hk
      have one : k = 1 := by omega
      simpa only [one] using first)
  have recover (z : ℂ) : F z = Complex.exp (w*z) * J z := by
    change F z = Complex.exp (w*z)*(Complex.exp (-w*z)*F z)
    rw [←mul_assoc,←Complex.exp_add]; simp
  have sign : (-1:ℂ)^r = 1 ∨ (-1:ℂ)^r = -1 :=
    (Nat.even_or_odd r).elim (fun h => Or.inl h.neg_one_pow) (fun h => Or.inr h.neg_one_pow)
  refine ⟨-b/Real.pi,(-1:ℂ)^r,sign,fun y => ?_⟩
  have sc : (↑(2*Real.pi*(-b/Real.pi)*y) : ℂ)*Complex.I = (-2*w)*(y:ℂ) := by
    unfold w; push_cast; field_simp [Real.pi_ne_zero]
  have q : F (-(y:ℂ)) = Complex.exp ((-2*w)*(y:ℂ)) * F y := by
    calc
      _ = Complex.exp (w * (-(y:ℂ))) * J (-(y:ℂ)) := recover _
      _ = Complex.exp (w * (-(y:ℂ))) * J (y:ℂ) := by rw [ev]
      _ = Complex.exp (((-2*w)*(y:ℂ)) + w*(y:ℂ))*J (y:ℂ) :=
        congrArg (fun t : ℂ => Complex.exp t * J (y:ℂ)) (by ring)
      _ = Complex.exp ((-2*w)*(y:ℂ))*(Complex.exp (w*(y:ℂ))*J (y:ℂ)) := by
        rw [Complex.exp_add,mul_assoc]
      _ = _ := by rw [←recover]
  rw [model,model,Complex.ofReal_neg,sc,q,←neg_one_mul (y:ℂ),mul_pow]
  ring

/-- Entire extension of the normalized Fourier transform. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let p := fun t : ℝ => (Real.exp t : ℂ) * U (Real.exp t)
    Integrable p → ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧ ∀ y : ℝ, H y = 𝓕 p y

/-- The remaining odd central coefficients of the regular factor. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let U := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
    let p := fun t : ℝ => (Real.exp t : ℂ) * U (Real.exp t)
    Integrable p → ∀ (r : ℕ) (F : ℂ → ℂ), (∀ z, AnalyticAt ℂ F z) → F 0 ≠ 0 →
      (∀ y : ℝ, 𝓕 p y = (y:ℂ)^r * F y) →
      let b := (deriv F 0 / F 0).im
      let J := fun z : ℂ => Complex.exp (-((b:ℂ)*Complex.I)*z) * F z
      ∀ k : ℕ, 3 ≤ k → Odd k → iteratedDeriv k J 0 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1.H2 := by
  intro lift test K _ _ _ E _ d W g
  let u := fun x : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n*x) : ℂ)
  let p := fun t : ℝ => (Real.exp t : ℂ) * u (Real.exp t)
  have form (c t : ℝ) : g c t = (Real.exp t : ℂ) * u (c*Real.exp t) := by
    have ht (n : ℕ) : c * n * Real.exp t = n * (c * Real.exp t) := by ring
    simp only [g,u,ht]
  rw [show g = _ from funext (fun c => funext (form c))]
  apply choose_scale u
  intro hi
  have hp : Integrable p := by simpa only [one_mul] using hi
  obtain ⟨H,hH,values⟩ := lift K E hp
  have herm : ∀ y, 𝓕 p (-y) = conj (𝓕 p y) := by
    intro y; apply hermitian
    intro t
    simp only [p,u,map_mul,Complex.conj_ofReal,Complex.conj_tsum,map_intCast]
  change ∃ (a : ℝ) (ε : ℂ), (ε=1 ∨ ε= -1) ∧ ∀ y : ℝ,
    𝓕 (fun t : ℝ => (Real.exp t : ℂ)*u (1*Real.exp t)) (-y) =
    ε*Complex.exp ((↑(2*Real.pi*a*y):ℂ)*Complex.I)*𝓕 (fun t : ℝ => (Real.exp t : ℂ)*u (1*Real.exp t)) y
  simp only [one_mul]
  rcases regular_factor H hH with zero | ⟨r,F,entire,unit,fac⟩
  · have hz (y : ℝ) : 𝓕 p y = 0 := by rw [←values y,zero]; rfl
    exact ⟨0,1,Or.inl rfl,fun y => by change 𝓕 p (-y)=_*𝓕 p y; rw [hz,hz,mul_zero]⟩
  · have model (y : ℝ) : 𝓕 p y = (y:ℂ)^r*F y := (values y).symm.trans (fac y)
    exact exact_phase (𝓕 p) r F entire unit model herm (test K E hp r F entire unit model)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1
