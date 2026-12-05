import FormalConjectures.Wikipedia.WallSunSun

/-! # Quadratic discriminant via an integral coordinate matrix -/
-- Original proof: @steveDOTdigital. Trace and basis simplifications: @Ciphore.

namespace OMA.Q
open QuadraticAlgebra NumberField Polynomial
variable {d : ℤ} [Fact (Squarefree d)] [Fact (d ≠ 1)]
abbrev K (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0
def be (d : ℤ) : K d := ⟨1/2,1/2⟩
theorem tr (x : K d) : Algebra.trace ℚ (K d) x = 2 * x.re := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis _ _), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis]
  ring
theorem ib (hd : d ≡ 1 [ZMOD 4]) : IsIntegral ℤ (be d) := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hd
  refine ⟨X^2 - X + C t, by monicity!, ?_⟩
  change aeval (be d) (X ^ 2 - X + C t) = 0
  simp only [map_add, map_sub, map_pow, aeval_X, aeval_C]
  have htQ : (1 : ℚ) - d = 4 * t := by exact_mod_cast ht
  ext <;> norm_num [be, pow_two] <;> linarith [htQ]
theorem fd (hd : d ≡ 1 [ZMOD 4]) : NumberField.discr (K d) = d := by
  let e := (integralBasis (K d)).indexEquiv (QuadraticAlgebra.basis (d : ℚ) 0)
  let b := (RingOfIntegers.basis (K d)).reindex e
  let v : Fin 2 → 𝓞 (K d) := ![1, ⟨be d, ib hd⟩]
  have hv : Algebra.discr ℤ v = d := by
    apply Int.cast_injective (α := ℚ)
    have hc (x y : 𝓞 (K d)) : ((x*y : 𝓞 (K d)) : K d) = (x : K d) * (y : K d) :=
      (algebraMap (𝓞 (K d)) (K d)).map_mul x y
    simp only [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    push_cast
    simp only [Algebra.coe_trace_int, hc]
    simp [tr, v, RingOfIntegers.coe_mk, be]
    ring
  have h := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [b.toMatrix_map_vecMul v, hv, NumberField.discr_eq_discr] at h
  have hu : IsUnit (b.toMatrix v).det := (Fact.out : Squarefree d) _ ⟨_, by simpa [pow_two] using h⟩
  simpa [pow_two, Int.isUnit_mul_self hu] using h.symm
end OMA.Q

theorem OMA.solution : type_of% @QuadraticAlgebra.discr_rat_of_modEq_one := by
  exact OMA.Q.fd
