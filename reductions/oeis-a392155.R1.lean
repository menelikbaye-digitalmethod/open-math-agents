import OMAStatements.S_oeis_a392155
import Mathlib

-- Reduction oeis-a392155.R1 of A392155: Lexicographically earliest sequence of distinct positive integers such that for any n > 0, a(k) + ... + a(n) is a prime number for
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined: a prime `p > L.sum` is admissible with `j = L.length`, since
  `L.drop L.length = []` (`adm_nonempty`). Hence `next` picks a positive number not used before
  (`next_spec`);
* since `pref (n + 1) = pref n ++ [next (pref n)]`, the term `a (n + 1)` is `next (pref n)`
  (`a_succ`), every earlier term lies in `pref n` (`a_mem_pref`) and the new one does not. This
  gives `Set.MapsTo` and `Set.InjOn`.
Surjectivity is split at 100. `H1`: every `m ≤ 100` occurs; numerically the first 100 terms are a
permutation of `1, …, 100`. `H2`: every `m > 100` occurs, which is the open part.
-/

namespace OMA.R_oeis_a392155_R1

open OMA.S_oeis_a392155

/-- The finite range of the permutation claim: every `m` in `[1, 100]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The open tail of the permutation claim: every `m > 100` occurs. -/
def H2 : Prop := ∀ m : ℕ, 100 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Some unused prime is always admissible. -/
theorem adm_nonempty (L : List ℕ) :
    {m : ℕ | 0 < m ∧ m ∉ L ∧ ∃ j ≤ L.length, Nat.Prime ((L.drop j).sum + m)}.Nonempty := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (L.sum + 1)
  refine ⟨p, hp.pos, ?_, L.length, le_rfl, ?_⟩
  · intro hmem
    have := List.le_sum_of_mem hmem
    omega
  · rw [List.drop_length, List.sum_nil, zero_add]
    exact hp

theorem next_spec (L : List ℕ) : 0 < next L ∧ next L ∉ L := by
  have h := Nat.sInf_mem (adm_nonempty L)
  exact ⟨h.1, h.2.1⟩

theorem pref_succ (n : ℕ) : pref (n + 1) = pref n ++ [next (pref n)] := rfl

theorem pref_length (n : ℕ) : (pref n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pref_succ, List.length_append, ih, List.length_singleton]

theorem a_succ (n : ℕ) : a (n + 1) = next (pref n) := by
  unfold a
  rw [show n + 1 - 1 = n by omega, pref_succ,
    List.getD_append_right _ _ _ _ (by rw [pref_length])]
  simp [pref_length]

theorem a_mem_pref {i j : ℕ} (h : i < j) : a (i + 1) ∈ pref j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [pref_succ]
    rcases Nat.lt_or_ge i j with h' | h'
    · exact List.mem_append_left _ (ih h')
    · have : i = j := by omega
      subst this
      rw [a_succ]
      exact List.mem_append_right _ (List.mem_singleton_self _)

theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_succ]
  exact (next_spec (pref k)).1

theorem a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (show i ≠ j by omega) with hij | hji
  · have hm := a_mem_pref hij
    rw [h, a_succ] at hm
    exact (next_spec (pref j)).2 hm
  · have hm := a_mem_pref hji
    rw [← h, a_succ] at hm
    exact (next_spec (pref i)).2 hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392155.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact a_pos hn
  · intro i hi j hj h
    exact a_inj hi hj h
  · intro m hm
    have hm1 : 1 ≤ m := hm
    rcases Nat.lt_or_ge 100 m with h | h
    · obtain ⟨n, hn, e⟩ := h2 m h
      exact ⟨n, hn, e⟩
    · obtain ⟨n, hn, e⟩ := h1 m hm1 h
      exact ⟨n, hn, e⟩

end OMA.R_oeis_a392155_R1
