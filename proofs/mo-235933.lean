import OMAStatements.S_mo_235933
import Mathlib

namespace OMA.P_mo_235933

/-- A variable is not a square in the field of rational functions over a field. -/
lemma X_not_sq {k : Type} [Field k] {I : Type} (i : I)
    (y : FractionRing (MvPolynomial I k))
    (hy : y * y = algebraMap (MvPolynomial I k) _ (MvPolynomial.X i)) : False := by
  have hint : IsIntegral (MvPolynomial I k) y := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X i),
      Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp [pow_two, hy]
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hp, ← map_mul] at hy
  have h2 : p * p = MvPolynomial.X i := IsFractionRing.injective _ _ hy
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at h2
    exact MvPolynomial.X_ne_zero i h2.symm
  have h3 := congrArg MvPolynomial.totalDegree h2
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 hp0, MvPolynomial.totalDegree_X] at h3
  omega

end OMA.P_mo_235933

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235933.main) := by
  rintro ⟨I, hI, ⟨e⟩⟩
  obtain ⟨i⟩ : Nonempty I := inferInstance
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (e.symm (algebraMap (MvPolynomial I (AlgebraicClosure ℚ)) _ (MvPolynomial.X i)))
    (n := 2) (by norm_num)
  apply OMA.P_mo_235933.X_not_sq i (e z)
  rw [← map_mul, ← pow_two, hz]
  simp
