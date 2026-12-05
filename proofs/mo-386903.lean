import OMAStatements.S_mo_386903
import Mathlib

open Polynomial

namespace OMA.S_mo_386903

private lemma hasDerivAt_eval_exp (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t => p.eval (Real.exp t))
      (p.derivative.eval (Real.exp x) * Real.exp x) x :=
  (p.hasDerivAt (Real.exp x)).comp x (Real.hasDerivAt_exp x)

private lemma hasDerivAt_eval_log (p : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => p.eval (Real.log t))
      (p.derivative.eval (Real.log x) * x⁻¹) x :=
  (p.hasDerivAt (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')

private lemma quad_has_double_root_pos (a b c : ℝ) (ha : a ≠ 0) :
    (∃ y : ℝ, 0 < y ∧
      (C a * X ^ 2 + C b * X + C c).eval y = 0 ∧
      (C a * X ^ 2 + C b * X + C c).derivative.eval y = 0) ↔
      discrim a b c = 0 ∧ 0 < -b / (2 * a) := by
  have hd : (C a * X ^ 2 + C b * X + C c).derivative = C (2 * a) * X + C b := by
    simp [derivative_add, derivative_mul, derivative_C, derivative_pow, map_mul, map_ofNat]
    ring
  rw [hd]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, discrim]
  constructor
  · rintro ⟨y, hypos, hval, hder⟩
    have hy : y = -b / (2 * a) := by
      have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
      field_simp [h2a]
      linarith
    subst hy
    refine ⟨?_, hypos⟩
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    have h4a : 4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
    field_simp [h2a] at hval
    nlinarith
  · rintro ⟨hdisc, hpos⟩
    refine ⟨-b / (2 * a), hpos, ?_, ?_⟩
    · have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
      field_simp [h2a]
      nlinarith
    · have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
      field_simp [h2a]
      ring

private lemma quad_has_double_root (a b c : ℝ) (ha : a ≠ 0) :
    (∃ y : ℝ,
      (C a * X ^ 2 + C b * X + C c).eval y = 0 ∧
      (C a * X ^ 2 + C b * X + C c).derivative.eval y = 0) ↔
      discrim a b c = 0 := by
  have hd : (C a * X ^ 2 + C b * X + C c).derivative = C (2 * a) * X + C b := by
    simp [derivative_add, derivative_mul, derivative_C, derivative_pow, map_mul, map_ofNat]
    ring
  rw [hd]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, discrim]
  constructor
  · rintro ⟨y, hval, hder⟩
    have hy : y = -b / (2 * a) := by
      have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
      field_simp [h2a]
      linarith
    subst hy
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    field_simp [h2a] at hval
    nlinarith
  · intro hdisc
    refine ⟨-b / (2 * a), ?_, ?_⟩
    · have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
      field_simp [h2a]
      nlinarith
    · have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
      field_simp [h2a]
      ring

private theorem w_main :
    (∀ p : ℝ[X],
      ((∃ x : ℝ, MultipleZero (fun t => p.eval (Real.exp t)) x) ↔
        ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0) ∧
      ((∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => p.eval (Real.log t)) x) ↔
        ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0)) ∧
    (∀ a b c : ℝ, a ≠ 0 →
      ((∃ x : ℝ, MultipleZero (fun t => a * Real.exp t ^ 2 + b * Real.exp t + c) x) ↔
        discrim a b c = 0 ∧ 0 < -b / (2 * a)) ∧
      ((∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => a * Real.log t ^ 2 + b * Real.log t + c) x) ↔
        discrim a b c = 0)) := by
  have hpart1 : ∀ p : ℝ[X],
      ((∃ x : ℝ, MultipleZero (fun t => p.eval (Real.exp t)) x) ↔
        ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0) ∧
      ((∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => p.eval (Real.log t)) x) ↔
        ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0) := by
    intro p
    constructor
    · constructor
      · rintro ⟨x, hval, hder⟩
        rw [(hasDerivAt_eval_exp p x).deriv] at hder
        refine ⟨Real.exp x, Real.exp_pos x, hval, ?_⟩
        exact (mul_eq_zero.mp hder).resolve_right (Real.exp_ne_zero x)
      · rintro ⟨y, hypos, hval, hder⟩
        refine ⟨Real.log y, ?_, ?_⟩
        · simpa [Real.exp_log hypos] using hval
        · rw [(hasDerivAt_eval_exp p (Real.log y)).deriv, Real.exp_log hypos, hder, zero_mul]
    · constructor
      · rintro ⟨x, hxpos, hval, hder⟩
        rw [(hasDerivAt_eval_log p hxpos).deriv] at hder
        refine ⟨Real.log x, hval, ?_⟩
        exact (mul_eq_zero.mp hder).resolve_right (inv_ne_zero hxpos.ne')
      · rintro ⟨y, hval, hder⟩
        refine ⟨Real.exp y, Real.exp_pos y, ?_, ?_⟩
        · simpa [Real.log_exp] using hval
        · rw [(hasDerivAt_eval_log p (Real.exp_pos y)).deriv, Real.log_exp, hder, zero_mul]
  refine ⟨hpart1, fun a b c ha => ?_⟩
  let p : ℝ[X] := C a * X ^ 2 + C b * X + C c
  have hp_exp : (fun t => a * Real.exp t ^ 2 + b * Real.exp t + c) =
      (fun t => p.eval (Real.exp t)) := by
    ext t; simp [p]
  have hp_log : (fun t => a * Real.log t ^ 2 + b * Real.log t + c) =
      (fun t => p.eval (Real.log t)) := by
    ext t; simp [p]
  rw [hp_exp, hp_log, (hpart1 p).1, (hpart1 p).2]
  exact ⟨quad_has_double_root_pos a b c ha, quad_has_double_root a b c ha⟩

end OMA.S_mo_386903

theorem OMA.solution : type_of% @OMA.S_mo_386903.main := OMA.S_mo_386903.w_main
