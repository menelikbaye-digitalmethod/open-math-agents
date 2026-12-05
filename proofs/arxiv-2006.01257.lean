import OMAStatements.S_arxiv_2006_01257
import Mathlib

open NumberField Polynomial

theorem OMA.charpoly_two (E : Type*) [Field E] [NumberField E] (h : Module.finrank ℚ E = 2)
    (x : 𝓞 E) :
    (Algebra.lmul ℤ (𝓞 E) x).charpoly =
      X ^ 2 - C (Algebra.trace ℤ (𝓞 E) x) * X + C (Algebra.norm ℤ x) := by
  have hr : Module.finrank ℤ (𝓞 E) = 2 := (NumberField.RingOfIntegers.rank E).trans h
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 E) hr
  rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_fin_two, Algebra.trace_eq_matrix_trace b,
    Algebra.norm_eq_matrix_det b]
  simp [Matrix.trace_fin_two, Algebra.leftMulMatrix_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_01257.main := by
  intro E _ _ _ h η N _ a
  rw [OMA.charpoly_two E h]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_intCast, Polynomial.IsRoot.def, eval_add, eval_sub, eval_pow,
    eval_mul, eval_X, eval_C, eval_intCast, eq_intCast]
  have hu : (a : ZMod N) * (↑a⁻¹ : ZMod N) = 1 := Units.mul_inv a
  constructor
  · intro h1
    linear_combination (↑a⁻¹ : ZMod N) * h1 +
      ((Algebra.trace ℤ (𝓞 E) (η : 𝓞 E) : ZMod N) - a) * hu
  · intro h1
    linear_combination (a : ZMod N) * h1 - (Algebra.norm ℤ (η : 𝓞 E) : ZMod N) * hu
