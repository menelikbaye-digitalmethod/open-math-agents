import OMAStatements.S_mo_455029
import Mathlib

open OMA.S_mo_455029

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455029.main) := by
  intro closure
  let X : Field := fun p => (0, p.1 * Real.cos p.2)
  let Y : Field := fun p => (Real.sin p.2, 0)
  have hx : CylinderField X := by
    constructor
    · dsimp [X]; fun_prop
    · intro x θ; simp [X, Real.cos_add_two_pi]
  have hy : CylinderField Y := by
    constructor
    · dsimp [Y]; fun_prop
    · intro x θ; simp [Y, Real.sin_add_two_pi]
  have ux : Uniform X := by intro x y; rfl
  have uy : Uniform Y := by intro x y; rfl
  have h := closure X Y hx hy ux uy 0 1
  have hb (x θ : ℝ) : bracketNormal X Y x θ = x * Real.cos θ ^ 2 := by
    simp [bracketNormal, X, Y, Real.deriv_sin]; ring
  simp only [hb, zero_mul, one_mul, intervalIntegral.integral_zero, integral_cos_sq] at h
  simp at h
  linarith [Real.pi_pos]
