import OMAStatements.S_oeis_a077220

-- Reduction oeis-a077220.R1 of A077220: a(1) = 1; thereafter a(n) is smallest number not occurring earlier such that a(n-1)+a(n) is a triangular number.
-- Credit: @hafidh561
-- Proved here: the sequence is well defined (each step has an unused admissible candidate) and the
-- values `a n` are pairwise distinct. Those two facts are the uniqueness half of the target
-- "a is a permutation of the positive integers". H1 and H2 are the remaining existence half,
-- split by the parity of `m` (a residue-class split).

namespace OMA.R_oeis_a077220_R1

open OMA.S_oeis_a077220

/-- Every state has an admissible unused next term: taking a triangular number `t` at least as large
as the current term plus one more than every used term gives the candidate `t - st.1`. -/
theorem candidate_nonempty (st : ℕ × Finset ℕ) :
    ({m : ℕ | 1 ≤ m ∧ m ∉ st.2 ∧ isTriangular (st.1 + m)} : Set ℕ).Nonempty := by
  set B : ℕ := st.2.sup id with hB
  set N : ℕ := st.1 + B + 1 with hN
  have h1 : N ≤ N * (2 * N + 1) := Nat.le_mul_of_pos_right N (by omega)
  refine ⟨N * (2 * N + 1) - st.1, by omega, ?_, ⟨2 * N, ?_⟩⟩
  · intro hmem
    have hle : N * (2 * N + 1) - st.1 ≤ B := by
      have hsup := Finset.le_sup (s := st.2) (f := id) hmem
      simpa [hB] using hsup
    omega
  · rw [Nat.add_sub_cancel' (by omega : st.1 ≤ N * (2 * N + 1))]
    ring

/-- The term chosen by `step` is not among the used terms. -/
theorem step_fst_not_mem (st : ℕ × Finset ℕ) : (step st).1 ∉ st.2 :=
  (Nat.sInf_mem (candidate_nonempty st)).2.1

/-- The term `a (n + 1)` is the first component of `step` applied to the `n`-th state. -/
theorem a_succ_eq (n : ℕ) :
    a (n + 1) = (step (Nat.iterate step n (1, {1}))).1 := by
  change (Nat.iterate step (n + 1) (1, {1})).1
      = (step (Nat.iterate step n (1, {1}))).1
  rw [Function.iterate_succ_apply']

/-- The used set after `n + 1` steps is the old used set plus the term `a (n + 1)`. -/
theorem used_succ (n : ℕ) :
    (Nat.iterate step (n + 1) (1, {1})).2
      = insert (a (n + 1)) (Nat.iterate step n (1, {1})).2 := by
  rw [Function.iterate_succ_apply', a_succ_eq n]
  rfl

/-- Every term is used from the moment it is chosen. -/
theorem a_mem_state (n : ℕ) : a n ∈ (Nat.iterate step n (1, {1})).2 := by
  cases n with
  | zero => exact Finset.mem_singleton_self 1
  | succ k =>
      rw [used_succ k]
      exact Finset.mem_insert_self _ _

/-- A term is not among the used terms of the previous step. -/
theorem a_succ_not_mem (n : ℕ) :
    a (n + 1) ∉ (Nat.iterate step n (1, {1})).2 := by
  change (Nat.iterate step (n + 1) (1, {1})).1 ∉ (Nat.iterate step n (1, {1})).2
  rw [Function.iterate_succ_apply']
  exact step_fst_not_mem _

/-- The used sets grow with the index. -/
theorem used_mono : Monotone fun n => (Nat.iterate step n (1, {1})).2 := by
  apply monotone_nat_of_le_succ
  intro n
  rw [used_succ n]
  exact Finset.subset_insert _ _

/-- No value occurs twice: the uniqueness half of the target. -/
theorem injective_a : Function.Injective a := by
  intro n n' h
  rcases lt_trichotomy n n' with hlt | heq | hgt
  · have h2 : a n ∈ (Nat.iterate step (n' - 1) (1, {1})).2 :=
      used_mono (by omega : n ≤ n' - 1) (a_mem_state n)
    rw [h] at h2
    have hnot := a_succ_not_mem (n' - 1)
    rw [show n' - 1 + 1 = n' by omega] at hnot
    exact absurd h2 hnot
  · exact heq
  · have h2 : a n' ∈ (Nat.iterate step (n - 1) (1, {1})).2 :=
      used_mono (by omega : n' ≤ n - 1) (a_mem_state n')
    rw [← h] at h2
    have hnot := a_succ_not_mem (n - 1)
    rw [show n - 1 + 1 = n by omega] at hnot
    exact absurd h2 hnot

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → Odd m → ∃ n : ℕ, a n = m

def H2 : Prop := ∀ m : ℕ, 1 ≤ m → Even m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077220.main := by
  intro h1 h2 m hm
  obtain ⟨n, hn⟩ : ∃ n, a n = m := by
    rcases Nat.even_or_odd m with he | ho
    · exact h2 m hm he
    · exact h1 m hm ho
  refine ⟨n, hn, ?_⟩
  intro n' hn'
  exact injective_a (hn'.trans hn.symm)

end OMA.R_oeis_a077220_R1
