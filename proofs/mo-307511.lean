import OMAStatements.S_mo_307511
import Mathlib

open OMA.S_mo_307511

private lemma hder (t : ℝ) : HasDerivAt (fun s : ℝ => (equator s : ℂ)) ((equator t : ℂ) * Complex.I) t := by
  change HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
  exact h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307511.main) := by
  intro h
  have hs : ContDiff ℝ ⊤ (fun t : ℝ => (equator t : ℂ)) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have e := h (ContinuousMap.id Circle) 1 continuous_const hs (by simpa using (contDiff_const (c := (1:ℂ)) : ContDiff ℝ ⊤ (fun _ : ℝ => (1:ℂ))))
  change chernNumber id = chernNumber (fun _ => 1) at e
  unfold chernNumber at e
  simp only [id_eq, (hder _).deriv, deriv_const, zero_div, intervalIntegral.integral_zero] at e
  have hi (t : ℝ) : (equator t : ℂ) * Complex.I / (equator t : ℂ) = Complex.I := by field_simp
  simp_rw [hi] at e
  simp [intervalIntegral.integral_const, Complex.real_smul, Real.pi_ne_zero, Complex.I_ne_zero] at e
