import OMAStatements.S_mo_293662

open MeasureTheory Set
open scoped ContDiff SchwartzMap ComplexConjugate

open OMA.S_mo_293662

private theorem odd_integral_zero (f : ℝ → ℂ) (hf : ∀ t, f (-t) = -f t) : (∫ t, f t) = 0 := by
  have H := integral_neg_eq_self f (volume : Measure ℝ)
  simp_rw [hf,integral_neg] at H
  linear_combination -(1/2:ℂ)*H

private theorem wavelet_odd {ψ : ℝ → ℂ} {x : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = -ψ u)
    (hx : ∀ u, x (-u) = x u) (ξ t : ℝ) : wavelet ψ x ξ (-t) = -wavelet ψ x ξ t := by
  unfold wavelet
  have H := integral_neg_eq_self (fun u : ℝ => (x u:ℂ)*ψ (ξ*(u-(-t)))) (volume : Measure ℝ)
  rw [← H, ← integral_neg]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  dsimp only
  rw [hx,show ξ*((-u)-(-t)) = -(ξ*(u-t)) by ring,hψ,mul_neg]

private theorem inner_vanishes {ψ : ℝ → ℂ} {x : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = -ψ u)
    (hx : ∀ u, x (-u) = x u) (w : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ∫ t : ℝ, weightedBispectrum ψ x w (p,t) = 0 := by
  apply odd_integral_zero
  intro t
  simp only [weightedBispectrum, wavelet_odd hψ hx, map_neg, neg_mul, mul_neg, neg_neg]

private theorem full_vanishes {ψ : ℝ → ℂ} {x : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = -ψ u)
    (hx : ∀ u, x (-u) = x u) (w : ℝ × ℝ → ℂ)
    (hw : Integrable (weightedBispectrum ψ x w) scaleTimeVolume) :
    (∫ p, weightedBispectrum ψ x w p ∂scaleTimeVolume) = 0 := by
  change (∫ p, weightedBispectrum ψ x w p ∂(volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) = 0
  rw [integral_prod (weightedBispectrum ψ x w) hw]
  simp only [inner_vanishes hψ hx w,integral_zero]

private noncomputable def bump (t : ℝ) : ℝ := Real.smoothTransition (1-t^2)

private theorem bump_even (t : ℝ) : bump (-t) = bump t := by simp [bump]

private theorem bump_nonneg (t : ℝ) : 0 ≤ bump t := Real.smoothTransition.nonneg _

private theorem bump_one : bump 0 = 1 := by simp [bump,Real.smoothTransition.one]

private theorem bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private theorem bump_outside {t : ℝ} (ht : t ∉ Icc (-1:ℝ) 1) : bump t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  by_contra hn
  have h : 0 < 1-t^2 := lt_of_not_ge hn
  apply ht
  constructor <;> nlinarith

private theorem bump_compact : HasCompactSupport bump :=
  HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc (fun _ => bump_outside)

private noncomputable def mother (t : ℝ) : ℂ := Complex.I*(t:ℂ)*(bump t:ℂ)

private theorem mother_smooth : ContDiff ℝ ∞ mother :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).mul (Complex.ofRealCLM.contDiff.comp bump_smooth)

private theorem mother_compact : HasCompactSupport mother := by
  apply HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc
  intro t ht
  simp [mother,bump_outside ht]

private theorem mother_odd (t : ℝ) : mother (-t) = -mother t := by
  rw [mother,mother,bump_even,Complex.ofReal_neg]
  ring

private theorem mother_nonzero : mother (1/2) ≠ 0 := by
  have H : 0 < bump (1/2) := Real.smoothTransition.pos_of_pos (by norm_num)
  unfold mother
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)))
    (Complex.ofReal_ne_zero.mpr H.ne')

private theorem moment_positive : 0 < ∫ t : ℝ, bump t^3 := by
  have hc : Continuous (fun t : ℝ => bump t^3) := bump_smooth.continuous.pow 3
  have hs : HasCompactSupport (fun t : ℝ => bump t^3) := by
    apply HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc
    intro t ht
    rw [bump_outside ht]; norm_num
  apply integral_pos_of_integrable_nonneg_nonzero (x:=(0:ℝ)) hc (hc.integrable_of_hasCompactSupport hs)
    (fun t => pow_nonneg (bump_nonneg t) 3)
  simp [bump_one]

private theorem example_wavelet_integrable (ξ t : ℝ) : Integrable (fun u : ℝ => (bump u:ℂ)*mother (ξ*(u-t))) := by
  have hφ : Continuous (fun u : ℝ => mother (ξ*(u-t))) := mother_smooth.continuous.comp (by fun_prop)
  have h : Continuous (fun u : ℝ => (bump u:ℂ)*mother (ξ*(u-t))) :=
    (Complex.continuous_ofReal.comp bump_smooth.continuous).mul hφ
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc
  intro u hu
  simp [bump_outside hu]

private theorem counterexample :
    ∃ (ψ : 𝓢(ℝ,ℂ)) (x : ℝ → ℝ), ψ ≠ 0 ∧ (∫ u : ℝ, ψ u) = 0 ∧
      (∀ u, (ψ (-u)).re = (ψ u).re ∧ (ψ (-u)).im = -(ψ u).im) ∧
      ContDiff ℝ ∞ x ∧ HasCompactSupport x ∧ (0 < ∫ t : ℝ, x t^3) ∧
      (∀ ξ t : ℝ, Integrable (fun u : ℝ => (x u:ℂ)*ψ (ξ*(u-t)))) ∧
      (∀ w : ℝ × ℝ → ℂ, Integrable (weightedBispectrum ψ x w) scaleTimeVolume →
        (∫ p, weightedBispectrum ψ x w p ∂scaleTimeVolume) = 0) := by
  let ψ := mother_compact.toSchwartzMap mother_smooth
  have hm (u : ℝ) : ψ u = mother u := rfl
  refine ⟨ψ,bump,?_,odd_integral_zero _ mother_odd,?_,bump_smooth,bump_compact,moment_positive,
    example_wavelet_integrable,?_⟩
  · intro hn
    have E := congrArg (fun φ : 𝓢(ℝ,ℂ) => φ (1/2)) hn
    exact mother_nonzero (by simpa only [hm,zero_apply] using E)
  · intro u
    simp only [hm]
    constructor
    · simp [mother,Complex.mul_re]
    · rw [mother_odd,Complex.neg_im]
  · intro w hw
    exact full_vanishes mother_odd bump_even w hw


theorem OMA.solution : type_of% @OMA.S_mo_293662.main := by
  exact ⟨fun _ _ hψ hx w hw => full_vanishes hψ hx w hw, counterexample⟩
