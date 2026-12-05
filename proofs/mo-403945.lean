import OMAStatements.S_mo_403945

namespace MO403945Proof

open OMA.S_mo_403945

instance (M : Finset ℕ) (k n : ℕ) : Decidable (Admissible M k n) := by
  unfold Admissible; infer_instance

lemma step (M : Finset ℕ) (v : ℕ) (h1 : Admissible M 2 v)
    (h2 : ∀ n < v, ¬ Admissible M 2 n) : sInf {n | Admissible M 2 n} = v := by
  apply le_antisymm (Nat.sInf_le h1)
  by_contra h
  have hm : sInf {n | Admissible M 2 n} ∈ {n | Admissible M 2 n} := Nat.sInf_mem ⟨v, h1⟩
  exact h2 _ (lt_of_not_ge h) hm

lemma seq_succ (k i : ℕ) :
    seq k (i + 1) = insert (sInf {n | Admissible (seq k i) k n}) (seq k i) := rfl

lemma e0 : seq 2 0 = {1, 2} := by decide

lemma e1 : seq 2 1 = {3, 1, 2} := by
  rw [seq_succ, e0, step _ 3 (by decide) (by decide)]

lemma e2 : seq 2 2 = {5, 3, 1, 2} := by
  rw [seq_succ, e1, step _ 5 (by decide) (by decide)]

lemma e3 : seq 2 3 = {8, 5, 3, 1, 2} := by
  rw [seq_succ, e2, step _ 8 (by decide) (by decide)]

lemma e4 : seq 2 4 = {13, 8, 5, 3, 1, 2} := by
  rw [seq_succ, e3, step _ 13 (by decide) (by decide)]

lemma e5 : seq 2 5 = {21, 13, 8, 5, 3, 1, 2} := by
  rw [seq_succ, e4, step _ 21 (by decide) (by decide)]

lemma e6 : seq 2 6 = {30, 21, 13, 8, 5, 3, 1, 2} := by
  rw [seq_succ, e5, step _ 30 (by decide) (by decide)]

lemma not_fib (j : ℕ) : Nat.fib j ≠ 30 := by
  rcases lt_or_ge j 9 with h | h
  · interval_cases j <;> decide
  · have : Nat.fib 9 ≤ Nat.fib j := Nat.fib_mono h
    have h9 : Nat.fib 9 = 34 := by decide
    omega

end MO403945Proof

open MO403945Proof in
theorem OMA.solution : type_of% @OMA.S_mo_403945.main := by
  intro h
  obtain ⟨j, hj⟩ := h 6 30 (by rw [e6]; decide)
  exact not_fib j hj.symm
