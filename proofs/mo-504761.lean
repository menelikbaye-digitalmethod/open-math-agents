import OMAStatements.S_mo_504761
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_504761.main := by
  constructor
  · intro p hp
    have h : p.comp (X + C 1) = C (Complex.exp 1) * p := by
      apply Polynomial.funext
      intro z
      simpa [eval_comp] using hp 1 0 z
    by_contra hn
    have hlead := congrArg Polynomial.leadingCoeff h
    rw [leadingCoeff_mul, leadingCoeff_C] at hlead
    have hc : (p.comp (X + C 1)).leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; decide), leadingCoeff_X_add_C]
      simp
    rw [hc] at hlead
    have he : Complex.exp 1 = 1 := by
      exact (mul_left_inj' (leadingCoeff_ne_zero.mpr hn)).mp (by simpa using hlead.symm)
    have hr : Real.exp 1 = 1 := by
      have hh := congrArg Complex.re he
      simpa only [Complex.exp_re, Complex.one_re, Complex.one_im, Real.cos_zero, mul_one] using hh
    exact (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)) hr
  · refine ⟨Complex.exp, Complex.differentiable_exp, by simp, ?_⟩
    intro m n z
    rw [add_assoc, Complex.exp_add, mul_comm]
