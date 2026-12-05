import OMAStatements.S_mo_188290
import Mathlib

namespace OMA.W217_188290

open OMA.S_mo_188290 Polynomial

lemma intI : IsIntegral ℚ Complex.I :=
  ⟨X ^ 2 + 1, monic_X_pow_add_C 1 (by norm_num), by simp⟩

lemma intz : IsIntegral ℚ (1 + Complex.I) := IsIntegral.add isIntegral_one intI

lemma minpoly_conj (x : ℂ) : minpoly ℚ ((starRingEnd ℂ) x) = minpoly ℚ x :=
  minpoly.algEquiv_eq (AlgEquiv.restrictScalars ℚ Complex.conjAe) x

end OMA.W217_188290

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188290.main) := by
  rintro ⟨solve, _, h⟩
  have hc : (starRingEnd ℂ) (1 + Complex.I) = 1 - Complex.I := by
    simp [sub_eq_add_neg]
  have hmw : minpoly ℚ (1 - Complex.I) = minpoly ℚ (1 + Complex.I) := by
    rw [← hc]; exact OMA.W217_188290.minpoly_conj _
  have hz : OMA.S_mo_188290.HasDegreeBound ((minpoly ℚ (1 + Complex.I)).natDegree + 1)
      (1 + Complex.I) := ⟨OMA.W217_188290.intz, by omega⟩
  have hw : OMA.S_mo_188290.HasDegreeBound ((minpoly ℚ (1 + Complex.I)).natDegree + 1)
      (1 - Complex.I) :=
    ⟨IsIntegral.sub isIntegral_one OMA.W217_188290.intI, by rw [hmw]; omega⟩
  have heq : OMA.S_mo_188290.inputOf _ hz hw hw = OMA.S_mo_188290.inputOf _ hz hz hz := by
    apply Subtype.ext
    simp [OMA.S_mo_188290.inputOf, hmw]
  have h1 := (h _ _ _ _ hz hz hz 1).2 ⟨by norm_num, 1, 0, by simp⟩
  rw [← heq] at h1
  obtain ⟨-, r, s, hrs⟩ := (h _ _ _ _ hz hw hw 1).1 h1
  have hre := congrArg Complex.re hrs
  have him := congrArg Complex.im hrs
  simp at hre him
  linarith
