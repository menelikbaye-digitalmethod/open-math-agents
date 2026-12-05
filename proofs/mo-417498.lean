import OMAStatements.S_mo_417498

/-!
Write `Q = fromRows (U D) R` with `R = firstRow U * D`. Taking the first row commutes with right
multiplication, so from `A V = U D` we get `B V = Q`, hence `B = Q Vᴴ` and `Bᴴ = V Qᴴ`; moreover
`Qᴴ Q = Dᴴ Uᴴ U D + Rᴴ R = G`.

Therefore `Bᴴ B (V x) = V (G x)`, `B (V x) = Q x` and `Bᴴ y = V (Qᴴ y)`. Both equivalences follow
because `v ↦ V v` is injective (`Vᴴ V = 1`) and commutes with scalar multiplication.
-/

namespace MO417498

open Matrix OMA.S_mo_417498

theorem firstRow_mul {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) :
    firstRow (X * Y) = firstRow X * Y := by
  ext i j
  rfl

theorem aux {𝕂 : Type} [RCLike 𝕂] (n : ℕ) (A U V D : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (hA : A = U * D * Vᴴ) :
    fromRows A (firstRow A) * V = fromRows (U * D) (firstRow U * D)
    ∧ (fromRows A (firstRow A))ᴴ = V * (fromRows (U * D) (firstRow U * D))ᴴ
    ∧ (fromRows (U * D) (firstRow U * D))ᴴ * fromRows (U * D) (firstRow U * D)
        = Dᴴ * D + (firstRow U * D)ᴴ * (firstRow U * D) := by
  have hAV : A * V = U * D := by
    rw [hA, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hBV : fromRows A (firstRow A) * V = fromRows (U * D) (firstRow U * D) := by
    rw [Matrix.fromRows_mul, ← firstRow_mul, hAV, firstRow_mul]
  have hB : fromRows A (firstRow A) = fromRows (U * D) (firstRow U * D) * Vᴴ :=
    calc fromRows A (firstRow A) = fromRows A (firstRow A) * (V * Vᴴ) := by
          rw [hV', Matrix.mul_one]
      _ = fromRows A (firstRow A) * V * Vᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = fromRows (U * D) (firstRow U * D) * Vᴴ := by rw [hBV]
  refine ⟨hBV, ?_, ?_⟩
  · rw [hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

end MO417498

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_417498.main := by
  intro 𝕂 _ n A U V s _ hU hV hV' D hA B R Q G
  obtain ⟨hBV, hBH, hQQ⟩ := MO417498.aux n A U V D hU hV hV' hA
  have hBV' : B * V = Q := hBV
  have hBH' : Bᴴ = V * Qᴴ := hBH
  have hQQ' : Qᴴ * Q = G := hQQ
  have hinj : ∀ u w : Fin (n + 1) → 𝕂, V *ᵥ u = V *ᵥ w ↔ u = w := by
    intro u w
    constructor
    · intro h
      have h2 : Vᴴ *ᵥ (V *ᵥ u) = Vᴴ *ᵥ (V *ᵥ w) := by rw [h]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec,
        Matrix.one_mulVec] at h2
      exact h2
    · intro h
      rw [h]
  refine ⟨?_, ?_⟩
  · intro σ x
    have e1 : (Bᴴ * B) *ᵥ (V *ᵥ x) = V *ᵥ (G *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hBV', hBH', Matrix.mul_assoc, hQQ',
        ← Matrix.mulVec_mulVec]
    rw [e1, ← Matrix.mulVec_smul, hinj]
  · intro σ x y
    have e1 : B *ᵥ (V *ᵥ x) = Q *ᵥ x := by
      rw [Matrix.mulVec_mulVec, hBV']
    have e2 : Bᴴ *ᵥ y = V *ᵥ (Qᴴ *ᵥ y) := by
      rw [hBH', ← Matrix.mulVec_mulVec]
    rw [e1, e2, ← Matrix.mulVec_smul, hinj]
