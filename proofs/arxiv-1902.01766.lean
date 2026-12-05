import OMAStatements.S_arxiv_1902_01766

/-!
# Projected Arnoldi matrix identity

Source: Mashetti Ravibabu, Lemma 3 and equation (2.8) of Stability analysis of
improved Two-level orthogonal Arnoldi procedure. Registered by @unbowedgod in
statement PR #143008. Lean proof by @follperson with OpenAI Codex (gpt-6.2-astra).

This proves the stronger full projected-matrix equality before deriving the
registered upper-Hessenberg vanishing.
-/

open Matrix

namespace OMA

/-- The projected matrix equals the leading square block of the Hessenberg matrix. -/
theorem projected_matrix_eq
    {n k s : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin s) ℂ)
    (U₁ U₂ : Matrix (Fin s) (Fin k) ℂ)
    (W : Matrix (Fin n ⊕ Fin n) (Fin (k + 1)) ℂ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℂ)
    (hQ : Qᴴ * Q = 1) (hW : Wᴴ * W = 1)
    (hnest : fromRows (Q * U₁) (Q * U₂) = W.submatrix id Fin.castSucc)
    (hArnoldi : fromBlocks A B 1 0 * fromRows (Q * U₁) (Q * U₂) = W * H) :
    U₁ᴴ * Qᴴ * (A * (Q * U₁) + B * (Q * U₂)) + U₂ᴴ * U₁ =
      H.submatrix Fin.castSucc id := by
  let M : Matrix (Fin n ⊕ Fin n) (Fin k) ℂ := W.submatrix id Fin.castSucc
  let Z : Matrix (Fin n ⊕ Fin n) (Fin k) ℂ :=
    fromRows (A * (Q * U₁) + B * (Q * U₂)) (Q * U₁)
  have hZ : Z = W * H := by
    dsimp [Z]
    calc
      fromRows (A * (Q * U₁) + B * (Q * U₂)) (Q * U₁) =
          fromBlocks A B (1 : Matrix (Fin n) (Fin n) ℂ) 0 *
            fromRows (Q * U₁) (Q * U₂) := by
        rw [fromBlocks_mul_fromRows]
        simp
      _ = W * H := hArnoldi
  have hproj :
      U₁ᴴ * Qᴴ * (A * (Q * U₁) + B * (Q * U₂)) + U₂ᴴ * U₁ = Mᴴ * Z := by
    change _ = (W.submatrix id Fin.castSucc)ᴴ * Z
    rw [← hnest]
    dsimp [Z]
    simp only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.fromCols_mul_fromRows]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc U₂ᴴ Qᴴ Q, hQ]
    simp
  have hMW : Mᴴ * W =
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).submatrix Fin.castSucc id := by
    calc
      Mᴴ * W = (Wᴴ).submatrix Fin.castSucc id * W := by
        simp [M, Matrix.conjTranspose_submatrix]
      _ = (Wᴴ * W).submatrix Fin.castSucc id := by
        have he : Function.Bijective
            (id : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n)) := Function.bijective_id
        exact Matrix.submatrix_mul (M := Wᴴ) (N := W)
          (e₁ := Fin.castSucc) (e₂ := id) (e₃ := id) he
      _ = (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).submatrix Fin.castSucc id := by
        rw [hW]
  calc
    U₁ᴴ * Qᴴ * (A * (Q * U₁) + B * (Q * U₂)) + U₂ᴴ * U₁ = Mᴴ * Z := hproj
    _ = H.submatrix Fin.castSucc id := by
      rw [hZ, ← Matrix.mul_assoc, hMW]
      simpa using
        (Matrix.one_submatrix_mul (m := Fin (k + 1)) (o := Fin (k + 1))
          Fin.castSucc (Equiv.refl _) H)

end OMA

/-- The registered Arnoldi criterion follows from the full projected identity. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01766.main := by
  intro n k s A B Q U₁ U₂ W H hQ hW hnest hArnoldi hH i j hij
  rw [projected_matrix_eq A B Q U₁ U₂ W H hQ hW hnest hArnoldi]
  simpa using hH (Fin.castSucc i) j (by simpa using hij)
