import OMAStatements.S_mo_412564
import Mathlib
open OMA.S_mo_412564
private lemma para {d m} (A B : Block d m) : energy (A+B) + energy (A-B) = 2*(energy A + energy B) := by
  unfold energy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring
private lemma step {d m} (A B : Block d m) : energy (A + sgn A B • B) ≤ energy A + energy B := by
  have h := para A B
  unfold sgn
  split <;> rename_i ht
  · simp only [one_smul]; linarith
  · simp only [neg_smul, one_smul, ← sub_eq_add_neg]; linarith
private lemma prodR {d m} (A : ℕ → Block d m) (k : ℕ) : rot A k * A k = sgn (acc A k) (A k) • A k := by simp [rot, Matrix.smul_mul]
theorem OMA.solution : type_of% @OMA.S_mo_412564.main := by
  intro n d m hn hd hm A
  have hsum (t : ℕ) : (∑ k ∈ Finset.range t, rot A k * A k) = acc A t := by
    induction t with
    | zero => simp [acc]
    | succ t ih => rw [Finset.sum_range_succ, ih, prodR, acc]
  have hb (t : ℕ) : energy (acc A t) ≤ ∑ k ∈ Finset.range t, energy (A k) := by
    induction t with
    | zero => simp [acc, energy]
    | succ t ih => rw [acc, Finset.sum_range_succ]; exact (step _ _).trans (add_le_add_left ih _)
  rw [hsum]
  refine ⟨?_, hb n, ?_⟩
  · intro k _
    unfold rot sgn
    split <;> simp
  · intro R _
    have hpos (B : Block d m) : 0 ≤ energy B := by unfold energy; positivity
    exact (hb n).trans (le_add_of_nonneg_left (hpos _))
