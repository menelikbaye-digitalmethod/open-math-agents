import OMAStatements.S_mo_426292
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_426292.main := by
  intro m n _ A E C _ _ he b x
  have block (y : Fin n → ℝ) :
      (Matrix.fromBlocks E (-C) A 0) *ᵥ (Sum.elim y x) =
        Sum.elim (0 : Fin n → ℝ) b ↔ E *ᵥ y = C *ᵥ x ∧ A *ᵥ y = b := by
    simp [Matrix.fromBlocks_mulVec, Sum.elim_eq_iff, Matrix.neg_mulVec,
      ← sub_eq_add_neg, sub_eq_zero]
  let z := E⁻¹ *ᵥ (C *ᵥ x)
  have hz : E *ᵥ z = C *ᵥ x := by
    change E *ᵥ (E⁻¹ *ᵥ (C *ᵥ x)) = C *ᵥ x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E he, Matrix.one_mulVec]
  have unique (y : Fin n → ℝ) (h : E *ᵥ y = C *ᵥ x) : y = z := by
    have eq := congrArg (fun v ↦ E⁻¹ *ᵥ v) h
    simpa [z, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E he] using eq
  constructor
  · intro h
    exact ⟨z, (block z).2 ⟨hz, by simpa [z, Matrix.mulVec_mulVec, Matrix.mul_assoc] using h⟩,
      fun y hy ↦ unique y ((block y).1 hy).1⟩
  · rintro ⟨y,hy,_⟩
    obtain ⟨hE,hA⟩ := (block y).1 hy
    rw [unique y hE] at hA
    simpa [z, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hA
