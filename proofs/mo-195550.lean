import OMAStatements.S_mo_195550

open Matrix OMA.S_mo_195550

private theorem block {R : Type*} [CommRing R] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) (hD : IsUnit D) :
    (IsUnit (fromBlocks A B C D) ↔ IsUnit (A - B * D⁻¹ * C)) ∧
    (IsUnit (fromBlocks A B C D) → (fromBlocks A B C D)⁻¹ =
      assembleInverse B C D (A - B * D⁻¹ * C)⁻¹) := by
  let pivot := hD.invertible
  have h := isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := C) (D := D)
  simp only [invOf_eq_nonsing_inv] at h
  refine ⟨h, fun hM => ?_⟩
  let matrix := hM.invertible
  let schur : Invertible (A - B * ⅟D * C) := by
    simpa only [invOf_eq_nonsing_inv] using (h.mp hM).invertible
  simpa only [invOf_eq_nonsing_inv, assembleInverse] using invOf_fromBlocks₂₂_eq A B C D

theorem OMA.solution : type_of% @OMA.S_mo_195550.main := by
  intro R _ a b c P B C D S W T hD hW
  have h₁ := block P B C D hD
  have h₂ := block S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ hW
  rw [fromBlocks_toBlocks] at h₂
  exact ⟨h₁.1.trans h₂.1,
    fun h => (h₁.2 h).trans (congrArg (assembleInverse B C D) (h₂.2 (h₁.1.mp h)))⟩
