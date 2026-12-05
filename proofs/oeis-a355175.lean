import OMAStatements.S_oeis_a355175

open OMA.S_oeis_a355175

/-- Power sums over `Fin n`, up to the fourth power. -/
lemma A355175.s (n : ℕ) : ∑ j : Fin n, (j : ℚ) = n * (n - 1) / 2 ∧
    ∑ j : Fin n, (j : ℚ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 ∧
    ∑ j : Fin n, (j : ℚ) ^ 3 = n ^ 2 * (n - 1) ^ 2 / 4 ∧
    ∑ j : Fin n, (j : ℚ) ^ 4 = n * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a355175.main := by
  intro n
  -- (i - j)^2 = P C Pᵀ with P i b = i^b, so det (1 + P C Pᵀ) = det (1 + C Pᵀ P), a 3 × 3 determinant.
  let P := Matrix.of fun (i : Fin n) (b : Fin 3) => (i : ℚ) ^ (b : ℕ)
  have : quadraticToeplitz n = 1 + P * ((!![0, 0, 1; 0, -2, 0; 1, 0, 0] : Matrix _ _ ℚ) * P.transpose) := by
    ext i j
    simp [P, quadraticToeplitz, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct]
    ring
  unfold a
  rw [this, Matrix.det_one_add_mul_comm, Matrix.mul_assoc, Matrix.det_fin_three]
  simp [P, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct, ← pow_add]
  obtain ⟨h1, h2, h3, h4⟩ := A355175.s n
  ring_nf
  simp only [h1, h2, h3, h4]
  ring
