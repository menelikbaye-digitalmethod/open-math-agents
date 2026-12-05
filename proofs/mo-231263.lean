import OMAStatements.S_mo_231263
import Mathlib
open OMA.S_mo_231263

private lemma off_skew {d : ℕ} (v : Fin d → ℝ) : (off v).transpose = -off v := by
  ext i j
  cases i <;> cases j <;> simp [off, Matrix.transpose_apply, Matrix.fromBlocks]

private lemma comm_identity {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (h : A.transpose = -A) (v : Fin d → ℝ) :
    block A 0 * off v - off v * block A 0 = off (A.mulVec v) := by
  have hh : -Matrix.replicateRow Unit (A.mulVec v) =
      Matrix.replicateRow Unit v * A := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hk : A k j = - A j k := congrFun (congrFun h j) k
    rw [hk]
    ring
  simp [block, off, Matrix.fromBlocks_multiply,
    Matrix.replicateCol_mulVec, hh]
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks]

private lemma conj_identity {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    block Q 1 * off v * (block Q 1).transpose = off (Q.mulVec v) := by
  simp [block, off, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.replicateCol_mulVec]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.fromBlocks, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_231263.main := by
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v w h
    funext i
    exact congrFun (congrFun h (.inl i)) (.inr ())
  · intro v w c
    ext i j
    cases i <;> cases j <;> simp [off, Matrix.fromBlocks, mul_add] <;> ring
  · intro X
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨off_skew v, by simp [off, Matrix.fromBlocks], by simp [off, Matrix.fromBlocks]⟩
    · rintro ⟨hs, hzero, hlast⟩
      refine ⟨fun i => X (.inl i) (.inr ()), ?_⟩
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => simpa [off, Matrix.fromBlocks] using (hzero i j).symm
        | inr j => cases j; rfl
      | inr i =>
        cases i
        cases j with
        | inl j =>
          have h := congrFun (congrFun hs (.inl j)) (.inr ())
          simpa [off, Matrix.fromBlocks, Matrix.transpose_apply] using h.symm
        | inr j => cases j; simpa [off, Matrix.fromBlocks] using hlast.symm
  · exact fun A h v => comm_identity A h v
  · exact fun Q _ v => conj_identity Q v
