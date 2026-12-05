import OMAStatements.S_arxiv_2407_06008

open Polynomial OMA.S_arxiv_2407_06008 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_06008.main := by
  have hrec : ∀ n : ℕ, (qIntersectionMatrix (n + 2)).det =
      (1 + X ^ 2) * (qIntersectionMatrix (n + 1)).det - X ^ 2 * (qIntersectionMatrix n).det := by
    intro n
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : (qIntersectionMatrix (n + 2)).submatrix Fin.succ (Fin.succAbove 0) =
        qIntersectionMatrix (n + 1) := by
      ext i j
      simp [qIntersectionMatrix, Fin.ext_iff]
    have hz : ∀ j : Fin n, qIntersectionMatrix (n + 2) 0 j.succ.succ = 0 := by
      intro j
      simp [qIntersectionMatrix, Fin.ext_iff]
    have h1 : ((qIntersectionMatrix (n + 2)).submatrix Fin.succ
        (Fin.succAbove (Fin.succ 0))).det = -X * (qIntersectionMatrix n).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have h2 : ((qIntersectionMatrix (n + 2)).submatrix Fin.succ
          (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ =
          qIntersectionMatrix n := by
        ext i j
        simp [qIntersectionMatrix, Fin.ext_iff, Fin.succAbove]
      have hz2 : ∀ i : Fin n, (qIntersectionMatrix (n + 2)).submatrix Fin.succ
          (Fin.succAbove (Fin.succ 0)) i.succ 0 = 0 := by
        intro i
        simp [qIntersectionMatrix, Fin.ext_iff, Fin.succAbove]
      rw [h2]
      simp only [hz2]
      simp [qIntersectionMatrix, Fin.ext_iff, Fin.succAbove]
    rw [h0, h1]
    simp only [hz]
    simp [qIntersectionMatrix, Fin.ext_iff]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [qIntersectionMatrix]
    | 1, _ => simp [qIntersectionMatrix, Finset.sum_range_succ]
    | n + 2, ih =>
      rw [hrec, ih (n + 1) (by omega), ih n (by omega)]
      simp only [Finset.sum_range_succ]
      ring
