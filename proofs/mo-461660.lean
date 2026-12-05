import OMAStatements.S_mo_461660
import Mathlib
open Real


open OMA.S_mo_461660

private lemma firstMass (t z : ℝ) (hz : 0 < z) :
    mass (exp (-t)) 0 z = exp (1+(-t)*(1/z)) := by
  rw [mass, Real.zero_rpow (one_div_ne_zero hz.ne'), add_zero, ← Real.exp_mul, Real.exp_add]

private lemma firstNorm (t z : ℝ) (hz : 0 < z) :
    ynorm (exp (-t)) 0 z = exp (z-t) := by
  rw [ynorm, firstMass _ _ hz, ← Real.exp_mul]
  congr 1
  field_simp [hz.ne']
  <;> ring

private lemma firstValue (t z v : ℝ) (hz : 0 < z) :
    prescribed (exp (-t)) 0 z v = -(1+v*z)*exp (z-t) := by
  have hW : exp 1 * exp (-t) ^ (1/z) / mass (exp (-t)) 0 z = 1 := by
    rw [firstMass _ _ hz, ← Real.exp_mul, ← Real.exp_add, div_self (Real.exp_pos _).ne']
  rw [prescribed, hW, firstNorm _ _ hz, ← Real.exp_sub, Real.log_exp]
  field_simp [hz.ne']
  <;> ring

private lemma secondNorm (q z : ℝ) (hz : 0 < z) :
    ynorm 0 (exp q) z = exp q := by
  rw [ynorm,mass,Real.zero_rpow (one_div_ne_zero hz.ne'),mul_zero,zero_add,← Real.exp_mul,← Real.exp_mul]
  congr 1
  field_simp

private lemma secondValue (q z v : ℝ) (hz : 0 < z) :
    prescribed 0 (exp q) z v = 0 := by
  rw [prescribed,secondNorm _ _ hz,Real.zero_rpow (one_div_ne_zero hz.ne')]
  simp [(Real.exp_pos q).ne']

open Real Filter
open scoped Topology

/-- Contradiction for a state potential on the first mode, already from
horizontal exponent paths and paths of unit reciprocal-exponent slope. -/
private theorem noPotential : ¬ ∃ F : ℝ → ℝ → ℝ,
    (∀ t z : ℝ, z ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt (fun v => F v z) (-exp (z-t)) t) ∧
    (∀ t z : ℝ, z ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt (fun v => F v (z+(v-t))) (-(1+z)*exp (z-t)) t) := by
  rintro ⟨F, hh, hd⟩
  let C (z : ℝ) := F 0 z - exp z
  have hconst (t z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) : F t z = exp (z-t) + C z := by
    let g (v : ℝ) := F v z - exp (z-v)
    have hg (v : ℝ) : HasDerivAt g 0 v := by
      have h := (hh v z hz).sub (((hasDerivAt_const v z).sub (hasDerivAt_id v)).exp)
      simpa [g,Pi.sub_def] using h
    have h0 : g t = g 0 := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
      (fun x _ => (hg x).deriv) (Set.mem_univ _) (Set.mem_univ _)
    simpa [g,C] using (show F t z = exp (z-t) + (F 0 z - exp (z-0)) by dsimp [g] at h0; linarith)
  have hc (b a : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt C (-(1+b)*exp (b-a)) b := by
    have diag := hd a b hb
    have lin : HasDerivAt (fun w : ℝ => w-b+a) 1 b := by
      simpa using (((hasDerivAt_id b).sub_const b).add_const a)
    have hdiag : HasDerivAt (fun v => F v (b+(v-a))) (-(1+b)*exp (b-a)) ((b-b)+a) := by simpa using diag
    have hs := hdiag.comp b lin
    have heq : (fun w : ℝ => (F (w-b+a) (b+(w-b+a-a)))) =ᶠ[𝓝 b]
        (fun w => exp (b-a) + C w) := by
      filter_upwards [isOpen_Ioo.mem_nhds hb] with w hw
      rw [show b+(w-b+a-a) = w by ring,hconst _ w hw]
      ring_nf
    have hfix : HasDerivAt (fun w => exp (b-a) + C w) (-(1+b)*exp (b-a)) b := by
      apply HasDerivAt.congr_of_eventuallyEq _ heq.symm
      simpa only [Function.comp_def, mul_one] using hs
    simpa [Pi.sub_def] using hfix.sub_const (exp (b-a))
  have h := (hc (1/2) 0 (by constructor <;> norm_num)).unique
    (hc (1/2) 1 (by constructor <;> norm_num))
  have ht : exp ((1:ℝ)/2-1) < exp ((1:ℝ)/2-0) := Real.exp_lt_exp.mpr (by norm_num)
  linarith


theorem OMA.solution : type_of% @OMA.S_mo_461660.main := by
  constructor
  · rintro ⟨X,hX⟩
    apply noPotential
    refine ⟨X, ?_, ?_⟩
    · intro t z hz
      simpa [firstValue t z 0 hz.1] using hX t z 0 hz
    · intro t z hz
      simpa [firstValue t z 1 hz.1] using hX t z 1 hz
  · rintro ⟨L,hL⟩
    let q : ℝ := 1/2
    let E : ℝ := exp q
    have hz (τ : Times) : 0 < 1/2+(τ:ℝ) := by linarith [τ.property.1]
    have ha := hL 1 0 (by norm_num) (by norm_num) (by norm_num)
    have hb := hL 0 E (by norm_num) (exp_pos _).le (by simpa [E] using exp_pos q)
    have hcurves : (fun τ : Times => ynorm (exp (-(τ:ℝ))*1) 0 (1/2+(τ:ℝ))) =
        (fun τ : Times => ynorm (exp (-(τ:ℝ))*0) E (1/2+(τ:ℝ))) := by
      funext τ
      simp only [mul_one, mul_zero,E, firstNorm _ _ (hz τ), secondNorm _ _ (hz τ)]
      dsimp [q]; congr 1; ring
    have hr := ha.symm.trans ((congrArg L hcurves).trans hb)
    have hfirst : prescribed 1 0 (1/2) 1 = -(1+1*((1:ℝ)/2))*exp (1/2-0) := by
      simpa only [neg_zero, Real.exp_zero] using firstValue 0 (1/2) 1 (by norm_num)
    rw [hfirst] at hr
    change _ = prescribed 0 (exp q) (1/2) _ at hr
    rw [secondValue _ _ _ (by norm_num)] at hr
    nlinarith [Real.exp_pos ((1:ℝ)/2-0)]

