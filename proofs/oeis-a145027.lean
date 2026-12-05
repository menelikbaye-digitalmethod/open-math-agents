import OMAStatements.S_oeis_a145027

/-!
Proof of Mathar's comment on A145027. Write z k for the last coordinate of the k-th row of the
A000382 program, w k for its first. The program shifts the row, so z (k + 3) = w k, and it sets
w (k + 1) = 2 w k - z k. Hence the differences z (k + 1) - z k satisfy the tribonacci recurrence,
and they start 9, 16, 29 at k = 3, 4, 5, like a 4, a 5, a 6.
-/

namespace OMA.P_oeis_a145027

open OMA.S_oeis_a145027

lemma row_succ (k : ℕ) :
    matrixRow (k + 1) =
      (2 * (matrixRow k).1 - (matrixRow k).2.2.2, (matrixRow k).1, (matrixRow k).2.1,
        (matrixRow k).2.2.1) := by
  rcases h : matrixRow k with ⟨w, x, y, z⟩
  simp [matrixRow, h]

lemma z_shift (k : ℕ) : (matrixRow (k + 3)).2.2.2 = (matrixRow k).1 := by
  simp [row_succ]

lemma w_succ (k : ℕ) : (matrixRow (k + 1)).1 = 2 * (matrixRow k).1 - (matrixRow k).2.2.2 := by
  rw [row_succ]

lemma diff_eq (m : ℕ) : (a (m + 4) : ℤ) = (matrixRow (m + 4)).2.2.2 - (matrixRow (m + 3)).2.2.2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | j + 3, ih =>
      have h0 := ih j (by omega)
      have h1 := ih (j + 1) (by omega)
      have h2 := ih (j + 2) (by omega)
      have ha : a (j + 3 + 4) = a (j + 6) + a (j + 5) + a (j + 4) := rfl
      have e1 : (matrixRow (j + 3 + 4)).2.2.2 = (matrixRow (j + 4)).1 := z_shift (j + 4)
      have e2 : (matrixRow (j + 6)).2.2.2 = (matrixRow (j + 3)).1 := z_shift (j + 3)
      have e3 : (matrixRow (j + 4)).1 = 2 * (matrixRow (j + 3)).1 - (matrixRow (j + 3)).2.2.2 :=
        w_succ (j + 3)
      rw [ha]
      push_cast
      rw [h0, h1, h2, e1, show j + 3 + 3 = j + 6 by omega, e2, e3]
      ring

end OMA.P_oeis_a145027

open OMA.S_oeis_a145027 in
theorem OMA.solution : type_of% @OMA.S_oeis_a145027.main := by
  intro _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h1 : A000382 (m + 4 + 2) = (matrixRow (m + 4)).2.2.2 := by
    simp only [A000382, if_neg (show ¬ m + 4 + 2 < 4 by omega), if_neg (show m + 4 + 2 ≠ 4 by omega),
      show m + 4 + 2 - 2 = m + 4 by omega]
  have h2 : A000382 (m + 4 + 1) = (matrixRow (m + 3)).2.2.2 := by
    simp only [A000382, if_neg (show ¬ m + 4 + 1 < 4 by omega), if_neg (show m + 4 + 1 ≠ 4 by omega),
      show m + 4 + 1 - 2 = m + 3 by omega]
  rw [h1, h2]
  exact OMA.P_oeis_a145027.diff_eq m
