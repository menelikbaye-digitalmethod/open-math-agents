import OMAStatements.S_oeis_a263716

open OMA.S_oeis_a263716

private def seen (n : ℕ) := (traversal n).1

private theorem seen_succ (n : ℕ) : seen (n + 1) = insert (a n) (seen n) := rfl

private theorem next_entry (n : ℕ) : a (n + 1) =
    if step (a n) ∈ seen (n + 1) then firstMissing (seen (n + 1)) else step (a n) := rfl

private theorem mem_seen (k n : ℕ) :
    k ∈ seen n ↔ k = 0 ∨ ∃ i < n, a i = k := by
  induction n with
  | zero => simp [seen, traversal]
  | succ n ih =>
    rw [seen_succ, Finset.mem_insert, ih]
    constructor
    · rintro (h | h | ⟨i, hi, he⟩)
      · exact Or.inr ⟨n, by omega, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, he⟩
    · rintro (h | ⟨i, hi, he⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inr (Or.inr ⟨i, hlt, he⟩)
        · exact Or.inl he.symm

private theorem fresh_entry (n : ℕ) : a n ∉ seen n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [next_entry]
    split
    · exact Nat.find_spec (Infinite.exists_notMem_finset _)
    · assumption

private theorem pos_entry (n : ℕ) : 0 < a n := by
  have h := fresh_entry n
  rw [mem_seen] at h
  omega

private theorem distinct_entries : Function.Injective a := by
  have different (i j : ℕ) (h : i < j) : a i ≠ a j :=
    fun he => fresh_entry j ((mem_seen _ _).2 (Or.inr ⟨i, h, he⟩))
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (different i j h he).elim
  · exact h
  · exact (different j i h he.symm).elim

theorem OMA.solution : type_of% @OMA.S_oeis_a263716.main := by
  have tend := distinct_entries.nat_tendsto_atTop
  refine ⟨tend, ?_⟩
  intro collatz
  refine ⟨distinct_entries, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact pos_entry n
  · intro k hk
    change 0 < k at hk
    by_contra missing
    have unseen (n : ℕ) : k ∉ seen n := by
      rw [mem_seen]
      rintro (rfl | ⟨i, _, he⟩)
      · omega
      · exact missing ⟨i, he⟩
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp tend) (k + 1)
    have follows (n : ℕ) (hn : N ≤ n) : a (n + 1) = step (a n) := by
      rw [next_entry]
      split
      · rename_i repeatStep
        have upper : firstMissing (seen (n + 1)) ≤ k := Nat.find_min' (Infinite.exists_notMem_finset (seen (n + 1))) (unseen _)
        have lower := hN (n + 1) (by omega)
        rw [next_entry, if_pos repeatStep] at lower
        omega
      · rfl
    have orbit (t : ℕ) : a (N + t) = step^[t] (a N) := by
      induction t with
      | zero => rfl
      | succ t ih => rw [Nat.add_succ, follows (N + t) (by omega), ih, Function.iterate_succ_apply']
    obtain ⟨t, ht⟩ := collatz (a N) (pos_entry N)
    have hlarge := hN (N + t) (by omega)
    rw [orbit, ht] at hlarge
    omega
