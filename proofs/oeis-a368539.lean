import OMAStatements.S_oeis_a368539
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The sum of the entries of the square is the dot product of the column and
row totals. Swapping two entries in one row orders that row by the column
indices' row totals. The transposed argument orders each column. A tie in
the row totals would also be a tie in the column totals. A score-preserving
exchange in the tied columns would break just the column-total tie, which
contradicts the transposed order condition for the new optimizer.
-/

namespace OMA.A368539

open OMA.S_oeis_a368539
open scoped BigOperators

variable {n : ℕ}

private def rowTotal (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : ℤ :=
  ∑ j, (A i j : ℤ)

private def colTotal (A : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) : ℤ :=
  ∑ i, (A i j : ℤ)

private def totalScore (A : Matrix (Fin n) (Fin n) ℕ) : ℤ :=
  ∑ j, colTotal A j * rowTotal A j

private theorem totalScore_eq (A : Matrix (Fin n) (Fin n) ℕ) :
    totalScore A = (score A : ℤ) := by
  simp only [totalScore, colTotal, rowTotal, score, Matrix.mul_apply, Nat.cast_sum,
    Nat.cast_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, (A j i : ℤ) * A i k) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (A j i : ℤ) * A i k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, (A j i : ℤ) * A i k :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem optimal_totalScore {A B : Matrix (Fin n) (Fin n) ℕ}
    (hA : Optimal n A) (hB : Admissible n B) : totalScore B ≤ totalScore A := by
  rw [totalScore_eq, totalScore_eq]
  exact_mod_cast hA.2 B hB

private def exchangeColumns (i j k : Fin n) (r : Fin n) : Equiv.Perm (Fin n) :=
  if r = i then Equiv.swap j k else Equiv.refl _

/-- Exchange two cells in one row. -/
private def exchange (A : Matrix (Fin n) (Fin n) ℕ) (i j k : Fin n) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun r c => A r (exchangeColumns i j k r c)

private theorem admissible_exchange {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : Admissible n A) (i j k : Fin n) : Admissible n (exchange A i j k) := by
  refine ⟨fun r c => hA.1 r (exchangeColumns i j k r c), ?_⟩
  exact hA.2.comp (Equiv.prodCongrRight (exchangeColumns i j k)).injective

private theorem rowTotal_exchange (A : Matrix (Fin n) (Fin n) ℕ) (i j k r : Fin n) :
    rowTotal (exchange A i j k) r = rowTotal A r := by
  exact Equiv.sum_comp (exchangeColumns i j k r) (fun c => (A r c : ℤ))

private theorem sum_change_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℤ) (a : ι) (h : ∀ b, b ≠ a → g b = f b) :
    ∑ b, g b = (∑ b, f b) + (g a - f a) := by
  calc
    (∑ b, g b) = ∑ b, (f b + if b = a then g a - f a else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b = a
      · subst b
        simp
      · simp [hb, h b hb]
    _ = _ := by simp [Finset.sum_add_distrib]

private theorem colTotal_exchange (A : Matrix (Fin n) (Fin n) ℕ)
    (i j k c : Fin n) (hjk : j ≠ k) :
    colTotal (exchange A i j k) c =
      colTotal A c + (if c = j then (A i k : ℤ) - A i j else 0) +
        (if c = k then (A i j : ℤ) - A i k else 0) := by
  unfold colTotal
  rw [sum_change_one (fun r => (A r c : ℤ)) _ i]
  · by_cases hcj : c = j
    · subst c
      simp [exchange, exchangeColumns, hjk, Equiv.swap_apply_left]
    · by_cases hck : c = k
      · subst c
        simp [exchange, exchangeColumns, Ne.symm hjk, Equiv.swap_apply_right]
      · simp [exchange, exchangeColumns, hcj, hck, Equiv.swap_apply_of_ne_of_ne]
  · intro r hr
    simp [exchange, exchangeColumns, hr]

private theorem totalScore_exchange (A : Matrix (Fin n) (Fin n) ℕ) (i j k : Fin n)
    (hjk : j ≠ k) :
    totalScore (exchange A i j k) =
      totalScore A + ((A i j : ℤ) - A i k) * (rowTotal A k - rowTotal A j) := by
  unfold totalScore
  simp only [rowTotal_exchange, colTotal_exchange _ _ _ _ _ hjk, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private theorem entry_lt_of_rowTotal_lt {A : Matrix (Fin n) (Fin n) ℕ} (hA : Optimal n A)
    {j k : Fin n} (h : rowTotal A j < rowTotal A k) (i : Fin n) : A i j < A i k := by
  have hjk : j ≠ k := fun e => (ne_of_lt h) (congrArg (rowTotal A) e)
  have hAij : A i j ≠ A i k := by
    intro e
    have he : (i, j) = (i, k) := hA.1.2 e
    exact hjk (congrArg Prod.snd he)
  have hs := optimal_totalScore hA (admissible_exchange hA.1 i j k)
  rw [totalScore_exchange A i j k hjk] at hs
  by_contra! hki
  have hki' : (A i k : ℤ) < A i j := by exact_mod_cast lt_of_le_of_ne hki hAij.symm
  have hp := mul_pos (sub_pos.mpr hki') (sub_pos.mpr h)
  linarith

private theorem admissible_transpose {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : Admissible n A) : Admissible n A.transpose :=
  ⟨fun i j => hA.1 j i, hA.2.comp (Equiv.prodComm (Fin n) (Fin n)).injective⟩

private theorem totalScore_transpose (A : Matrix (Fin n) (Fin n) ℕ) :
    totalScore A.transpose = totalScore A := by
  unfold totalScore
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem optimal_transpose {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : Optimal n A) : Optimal n A.transpose := by
  refine ⟨admissible_transpose hA.1, fun B hB => ?_⟩
  have h := optimal_totalScore hA (admissible_transpose hB)
  rw [totalScore_transpose, ← totalScore_transpose A, totalScore_eq, totalScore_eq] at h
  exact_mod_cast h

private theorem entry_lt_of_colTotal_lt {A : Matrix (Fin n) (Fin n) ℕ} (hA : Optimal n A)
    {j k : Fin n} (h : colTotal A j < colTotal A k) (i : Fin n) : A j i < A k i :=
  entry_lt_of_rowTotal_lt (optimal_transpose hA) h i

private theorem colTotal_lt_of_rowTotal_lt {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : Optimal n A) {j k : Fin n} (h : rowTotal A j < rowTotal A k) :
    colTotal A j < colTotal A k := by
  unfold colTotal
  have h' (i : Fin n) : (A i j : ℤ) < A i k := by
    exact_mod_cast entry_lt_of_rowTotal_lt hA h i
  exact Finset.sum_lt_sum (fun i _ => (h' i).le) ⟨j, Finset.mem_univ _, h' j⟩

private theorem rowTotal_lt_of_colTotal_lt {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : Optimal n A) {j k : Fin n} (h : colTotal A j < colTotal A k) :
    rowTotal A j < rowTotal A k :=
  colTotal_lt_of_rowTotal_lt (optimal_transpose hA) h

private theorem colTotal_eq_of_rowTotal_eq {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : Optimal n A) {j k : Fin n} (h : rowTotal A j = rowTotal A k) :
    colTotal A j = colTotal A k := by
  rcases lt_trichotomy (colTotal A j) (colTotal A k) with hlt | heq | hgt
  · exact ((ne_of_lt (rowTotal_lt_of_colTotal_lt hA hlt)) h).elim
  · exact heq
  · exact ((ne_of_lt (rowTotal_lt_of_colTotal_lt hA hgt)) h.symm).elim

/-- Breaking only the column-total tie would leave another optimizer with
strictly ordered column totals and equal row totals. -/
private theorem rowTotal_injective {A : Matrix (Fin n) (Fin n) ℕ} (hA : Optimal n A) :
    Function.Injective (rowTotal A) := by
  intro j k ht
  by_contra hjk
  let B := exchange A j j k
  have hBscore : totalScore B = totalScore A := by
    rw [show B = exchange A j j k from rfl, totalScore_exchange _ _ _ _ hjk, ht]
    simp
  have hBoptimal : Optimal n B := by
    refine ⟨admissible_exchange hA.1 j j k, fun D hD => ?_⟩
    have hs := optimal_totalScore hA hD
    rw [← hBscore, totalScore_eq, totalScore_eq] at hs
    exact_mod_cast hs
  have hBtie : rowTotal B j = rowTotal B k := by
    simpa only [B, rowTotal_exchange] using ht
  have hAcol := colTotal_eq_of_rowTotal_eq hA ht
  have hBcol := colTotal_eq_of_rowTotal_eq hBoptimal hBtie
  change colTotal (exchange A j j k) j = colTotal (exchange A j j k) k at hBcol
  simp only [colTotal_exchange _ _ _ _ _ hjk, if_true, if_neg hjk,
    if_neg (Ne.symm hjk), add_zero] at hBcol
  have hentry : (A j j : ℤ) = A j k := by linarith
  have he : (j, j) = (j, k) := hA.1.2 (by exact_mod_cast hentry)
  exact hjk (congrArg Prod.snd he)

private theorem diagonal_lt_of_rowTotal_lt {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : Optimal n A) {j k : Fin n} (h : rowTotal A j < rowTotal A k) :
    A j j < A k k :=
  (entry_lt_of_rowTotal_lt hA h j).trans
    (entry_lt_of_colTotal_lt hA (colTotal_lt_of_rowTotal_lt hA h) k)

private theorem rowTotal_lt_of_diagonal_lt {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : Optimal n A) {j k : Fin n} (h : A j j < A k k) :
    rowTotal A j < rowTotal A k := by
  rcases lt_trichotomy (rowTotal A j) (rowTotal A k) with hlt | heq | hgt
  · exact hlt
  · exact ((ne_of_lt h) (congrArg (fun i => A i i) (rowTotal_injective hA heq))).elim
  · exact ((not_lt_of_gt (diagonal_lt_of_rowTotal_lt hA hgt)) h).elim

end OMA.A368539

theorem OMA.solution : type_of% @OMA.S_oeis_a368539.main := by
  intro n A σ hA hσ
  constructor
  · intro i j k hjk
    exact OMA.A368539.entry_lt_of_rowTotal_lt hA
      (OMA.A368539.rowTotal_lt_of_diagonal_lt hA (hσ hjk)) (σ i)
  · intro i j k hjk
    exact OMA.A368539.entry_lt_of_colTotal_lt hA
      (OMA.A368539.colTotal_lt_of_rowTotal_lt hA
        (OMA.A368539.rowTotal_lt_of_diagonal_lt hA (hσ hjk))) (σ i)
