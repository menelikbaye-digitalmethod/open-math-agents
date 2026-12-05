import OMAStatements.S_mo_460672
import Mathlib

namespace OMA.helper460672

open ModularForm UpperHalfPlane MatrixGroups

lemma E6_I : E₆ UpperHalfPlane.I = 0 := by
  have hS : (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
  have h0 := SlashInvariantFormClass.slash_action_eq E₆ _ hS
  change ((E₆ : ℍ → ℂ) ∣[(6:ℤ)] ModularGroup.S) = E₆ at h0
  have h := congrFun h0 UpperHalfPlane.I
  rw [SlashInvariantForm.slash_S_apply] at h
  have h2 : UpperHalfPlane.mk (-(UpperHalfPlane.I : ℂ))⁻¹ UpperHalfPlane.I.im_inv_neg_coe_pos
      = UpperHalfPlane.I := by
    ext; simp
  rw [h2] at h
  have h3 : ((UpperHalfPlane.I : ℂ)) ^ (-(6:ℤ)) = -1 := by
    rw [show (6:ℤ) = ((6:ℕ):ℤ) from rfl, zpow_neg, zpow_natCast]
    have : Complex.I ^ 6 = -1 := by
      rw [show (6:ℕ) = 2*3 from rfl, pow_mul]; simp; norm_num
    rw [UpperHalfPlane.coe_I, this]; norm_num
  rw [h3] at h
  linear_combination (-1/2 : ℂ) * h

lemma E6_ne : E₆ ≠ 0 := by
  intro h
  have := (ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL E₆).2 h
  have h1 := E₆_qExpansion_coeff_one
  rw [this] at h1
  simp at h1

end OMA.helper460672

theorem OMA.solution : type_of% @OMA.S_mo_460672.main := by
  refine ⟨OMA.helper460672.E6_ne, ?_⟩
  rintro ⟨N, r, c, hN, hc, h⟩
  have := h UpperHalfPlane.I
  rw [OMA.helper460672.E6_I] at this
  symm at this
  rcases mul_eq_zero.1 this with h0 | h0
  · exact hc h0
  · rcases (Finset.prod_eq_zero_iff.1 h0) with ⟨d, hd, hz⟩
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hmem : ((d : ℂ) * (UpperHalfPlane.I : ℂ)) ∈ UpperHalfPlane.upperHalfPlaneSet := by
      show 0 < ((d : ℂ) * (UpperHalfPlane.I : ℂ)).im
      simp
      exact_mod_cast hd0
    exact zpow_ne_zero _ (ModularForm.eta_ne_zero hmem) hz
