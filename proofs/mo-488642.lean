import OMAStatements.S_mo_488642
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_488642.main := by
  let a : ℂ := I / 10
  let f : ℝ → ℂ := fun t => exp (a * (t : ℂ))
  let z := f (2 * Real.pi)
  have hz : IsPrimitiveRoot z 10 := by
    convert Complex.isPrimitiveRoot_exp 10 (by decide) using 1 <;> simp [z, f, a] <;> ring_nf
  have hd (t : ℝ) : HasDerivAt f (f t * a) t := by
    simpa [f] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a).cexp
  have hper (t : ℝ) : f (t + 2 * Real.pi) = z * f t := by
    dsimp [z, f]
    rw [Complex.ofReal_add, mul_add, exp_add, mul_comm (exp _)]
  refine ⟨z, f, fun t => f t * a, hz.pow_eq_one, ?_, by simp [f], ?_, ?_⟩
  · intro h
    have := hz.dvd_of_pow_eq_one 2 h
    norm_num at this
  · intro t
    refine ⟨hd t, ?_⟩
    have he : f t * a * a = -f t / 100 := by
      dsimp [a]
      linear_combination (f t / 100) * Complex.I_mul_I
    simpa only [he] using (hd t).mul_const a
  · intro t
    refine ⟨hper t, ?_⟩
    change f (t + 2 * Real.pi) * a = z * (f t * a)
    rw [hper, mul_assoc]
