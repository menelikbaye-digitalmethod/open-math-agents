import OMAStatements.S_oeis_a330652
import Mathlib

/-!
Proof of A330652: (phi^phi - 1/phi)/2 equals the integral over (0, oo) of
exp(-x(2+phi)) (cosh x + sqrt 5 sinh x)^phi.
cosh x + sqrt 5 sinh x = e^x (phi - e^(-2x)/phi), so the integrand is
(phi - e^(-2x)/phi)^phi e^(-2x), the derivative of F x = phi/(2(phi+1)) (phi - e^(-2x)/phi)^(phi+1);
F 0 = 1/(2 phi) by phi - 1/phi = 1, and F tends to phi^phi/2.
-/

namespace OMA.P_oeis_a330652
open Filter Topology

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def c : ℝ := (phi ^ phi - 1 / phi) / 2


lemma phi_eq : phi = Real.goldenRatio := rfl
lemma phi_pos : 0 < phi := by rw [phi_eq]; exact Real.goldenRatio_pos
lemma one_lt_phi : 1 < phi := by rw [phi_eq]; exact Real.one_lt_goldenRatio
lemma phi_sq : phi ^ 2 = phi + 1 := by rw [phi_eq]; exact Real.goldenRatio_sq
lemma phi_sub_inv : phi - 1 / phi = 1 := by
  have h := phi_pos.ne'
  field_simp
  nlinarith [phi_sq]

noncomputable def g (x : ℝ) : ℝ := phi - Real.exp (-2 * x) / phi

lemma g_pos {x : ℝ} (hx : 0 ≤ x) : 0 < g x := by
  unfold g
  have h1 : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := phi_pos
  have : Real.exp (-2 * x) / phi ≤ 1 / phi := div_le_div_of_nonneg_right h1 hp.le
  have := phi_sub_inv
  linarith

lemma base_eq (x : ℝ) : Real.cosh x + Real.sqrt 5 * Real.sinh x = Real.exp x * g x := by
  unfold g
  rw [Real.cosh_eq, Real.sinh_eq]
  have hp := phi_pos.ne'
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have he : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [he]
  unfold phi at *
  field_simp
  linear_combination 4 * Real.exp (-x) * he2 - Real.exp (-x) * h5

lemma integrand_eq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x * (2 + phi)) * (Real.cosh x + Real.sqrt 5 * Real.sinh x) ^ phi
      = g x ^ phi * Real.exp (-2 * x) := by
  rw [base_eq, Real.mul_rpow (Real.exp_pos x).le (g_pos hx).le, ← Real.exp_mul]
  rw [← mul_assoc, ← Real.exp_add, mul_comm]
  congr 2
  ring

noncomputable def F (x : ℝ) : ℝ := phi / (2 * (phi + 1)) * g x ^ (phi + 1)

lemma hasDerivAt_g (x : ℝ) : HasDerivAt g (2 * Real.exp (-2 * x) / phi) x := by
  have h1 : HasDerivAt (fun y => Real.exp (-2 * y)) (Real.exp (-2 * x) * (-2)) x := by
    have := ((hasDerivAt_id x).const_mul (-2)).exp
    simpa using this
  have := (h1.div_const phi).const_sub phi
  have e : g = fun x => phi - Real.exp (-2 * x) / phi := rfl
  rw [e]
  refine this.congr_deriv ?_
  ring

lemma hasDerivAt_F {x : ℝ} (hx : 0 ≤ x) : HasDerivAt F (g x ^ phi * Real.exp (-2 * x)) x := by
  have h := ((hasDerivAt_g x).rpow_const (p := phi + 1) (Or.inl (g_pos hx).ne')).const_mul
    (phi / (2 * (phi + 1)))
  refine h.congr_deriv ?_
  have hp := phi_pos
  have hp1 : phi + 1 ≠ 0 := by linarith
  rw [add_sub_cancel_right]
  field_simp

lemma tendsto_F : Tendsto F atTop (𝓝 (phi / (2 * (phi + 1)) * phi ^ (phi + 1))) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have h2 : Tendsto g atTop (𝓝 phi) := by
    have := (h1.div_const phi).const_sub phi
    rw [zero_div, sub_zero] at this
    exact this
  have h3 := (h2.rpow_const (p := phi + 1) (Or.inl phi_pos.ne')).const_mul (phi / (2 * (phi + 1)))
  exact h3

lemma main_proof : c = ∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-x * (2 + phi)) * (Real.cosh x + Real.sqrt 5 * Real.sinh x) ^ phi := by
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => integrand_eq (le_of_lt hx))]
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun x hx => hasDerivAt_F hx)
    (fun x hx => mul_nonneg (Real.rpow_nonneg (g_pos (le_of_lt hx)).le _) (Real.exp_pos _).le)
    tendsto_F]
  have hg0 : g 0 = 1 := by unfold g; simpa using phi_sub_inv
  unfold F c
  rw [hg0, Real.one_rpow, Real.rpow_add_one phi_pos.ne', ← phi_sq]
  have hp := phi_pos.ne'
  field_simp

end OMA.P_oeis_a330652

theorem OMA.solution : type_of% @OMA.S_oeis_a330652.main := by
  have h := OMA.P_oeis_a330652.main_proof
  have e : OMA.P_oeis_a330652.phi = Real.goldenRatio := rfl
  unfold OMA.P_oeis_a330652.c at h
  rw [e] at h
  exact h
