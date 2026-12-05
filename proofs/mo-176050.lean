import OMAStatements.S_mo_176050
import Mathlib

namespace W205a

open Real

lemma hs (x : ℝ) : HasDerivAt (fun x : ℝ => sin (π * x)) (π * cos (π * x)) x := by
  have h := (Real.hasDerivAt_sin (π * x)).comp x ((hasDerivAt_id x).const_mul π)
  simpa [mul_comm, Function.comp_def] using h

lemma hc (x : ℝ) : HasDerivAt (fun x : ℝ => cos (π * x)) (-(π * sin (π * x))) x := by
  have h := (Real.hasDerivAt_cos (π * x)).comp x ((hasDerivAt_id x).const_mul π)
  simpa [mul_comm, Function.comp_def] using h

lemma d1 : deriv (fun x : ℝ => sin (π * x)) = fun x => π * cos (π * x) :=
  funext fun x => (hs x).deriv

lemma d2 (x : ℝ) : deriv (deriv (fun x : ℝ => sin (π * x))) x = -π ^ 2 * sin (π * x) := by
  rw [d1]
  have := ((hc x).const_mul π).deriv
  rw [this]; ring

lemma e1 : deriv (fun x : ℝ => sin (π * x) * sin (π * x)) =
    fun x => 2 * π * (sin (π * x) * cos (π * x)) :=
  funext fun x => by
    have h : HasDerivAt (fun x : ℝ => sin (π * x) * sin (π * x)) _ x := (hs x).mul (hs x)
    rw [h.deriv]; ring

lemma e2 (x : ℝ) : deriv (deriv (fun x : ℝ => sin (π * x) * sin (π * x))) x =
    2 * π ^ 2 * (cos (π * x) ^ 2 - sin (π * x) ^ 2) := by
  rw [e1]
  have h0 : HasDerivAt (fun x : ℝ => sin (π * x) * cos (π * x)) _ x := (hs x).mul (hc x)
  have h : HasDerivAt (fun x : ℝ => 2 * π * (sin (π * x) * cos (π * x))) _ x := h0.const_mul (2 * π)
  rw [h.deriv]; ring

lemma eig : OMA.S_mo_176050.IsDirichletEigenfunction (fun x : ℝ => sin (π * x)) := by
  refine ⟨Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), by simp, by simp,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, -π ^ 2, fun x _ => d2 x⟩
  have : π * (1 / 2) = π / 2 := by ring
  beta_reduce
  rw [this]; simp

end W205a

theorem OMA.solution : type_of% @OMA.S_mo_176050.main := by
  refine ⟨_, _, W205a.eig, W205a.eig, ?_⟩
  rintro ⟨-, -, -, -, μ, hμ⟩
  have h1 := hμ (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := hμ (1 / 4) ⟨by norm_num, by norm_num⟩
  rw [W205a.e2] at h1 h2
  beta_reduce at h1 h2
  have a1 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  have a2 : Real.pi * (1 / 4) = Real.pi / 4 := by ring
  rw [a1] at h1
  rw [a2] at h2
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four, Real.cos_pi_div_four] at h1 h2
  have h3 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← pow_two, h3] at h2
  have hpi := Real.pi_pos
  have : μ = 0 := by linarith
  rw [this] at h1
  nlinarith [sq_pos_of_pos hpi]
