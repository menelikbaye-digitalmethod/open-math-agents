import OMAStatements.S_oeis_a357595
import Mathlib

-- Reduction oeis-a357595.R1 of A357595: Lexicographically earliest infinite sequence of distinct positive integers such that a(n+1) is the least k != j, for which gcd(k,
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined. For a nonempty prefix `l`, `j = l.length + l.getLastD 0 ≥ 2`,
  and `j * (l.sum + 2)` is an admissible candidate (`adm_nonempty`), so `next` picks a positive
  number not used before (`step_of_inv`, `inv`);
* hence every term is positive (`a_pos`), and since `pre (n + 1) = pre n ++ [a n]`, every earlier
  term lies in the prefix while the new one does not, so `a` is injective (`a_inj`).
Surjectivity is split at 100. `H1`: every `m ≤ 100` occurs; numerically all of them occur among
`a 0, …, a 192`. `H2`: every `m > 100` occurs, which is the open part.
-/

namespace OMA.R_oeis_a357595_R1

open OMA.S_oeis_a357595

/-- The finite range of the permutation claim: every `m` in `[1, 100]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ n : ℕ, a n = m

/-- The open tail of the permutation claim: every `m > 100` occurs. -/
def H2 : Prop := ∀ m : ℕ, 100 < m → ∃ n : ℕ, a n = m

/-- For a nonempty prefix the candidate set of `next` is nonempty. -/
theorem adm_nonempty (l : List ℕ) (hj : 2 ≤ l.length + l.getLastD 0) :
    {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ l.length + l.getLastD 0 ∧
      1 < Nat.gcd k (l.length + l.getLastD 0)}.Nonempty := by
  set j := l.length + l.getLastD 0 with hjdef
  refine ⟨j * (l.sum + 2), ?_, ?_, ?_, ?_⟩
  · have : 0 < l.sum + 2 := by omega
    positivity
  · intro hmem
    have h1 := List.le_sum_of_mem hmem
    have h2 : 2 * (l.sum + 2) ≤ j * (l.sum + 2) := Nat.mul_le_mul_right _ hj
    omega
  · intro h
    have h2 : j * 1 < j * (l.sum + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]
    omega

theorem pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [a n] := rfl

/-- The new term is positive and unused, given that the prefix has positive entries. -/
theorem step_of_inv {n : ℕ} (hpos : ∀ z ∈ pre n, 0 < z) (hlen : (pre n).length = n) :
    0 < a n ∧ a n ∉ pre n := by
  unfold a next
  split_ifs with h
  · rw [h]
    simp
  · obtain ⟨L, b, hLb⟩ : ∃ L b, pre n = L ++ [b] := by
      rcases List.eq_nil_or_concat (pre n) with h0 | h0
      · exact absurd h0 h
      · obtain ⟨L, b, hc⟩ := h0
        exact ⟨L, b, by rw [hc, List.concat_eq_append]⟩
    have hb : 0 < b := hpos b (by rw [hLb]; simp)
    have hn : 1 ≤ n := by
      rw [← hlen, hLb]
      simp
    have hj : 2 ≤ (pre n).length + (pre n).getLastD 0 := by
      rw [hlen, hLb]
      simp
      omega
    have hs := Nat.sInf_mem (adm_nonempty (pre n) hj)
    exact ⟨hs.1, hs.2.1⟩

/-- The invariant: no repetitions, positive entries, `n` entries. -/
theorem inv (n : ℕ) : (pre n).Nodup ∧ (∀ z ∈ pre n, 0 < z) ∧ (pre n).length = n := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    obtain ⟨hnd, hpos, hlen⟩ := ih
    have hs := step_of_inv hpos hlen
    rw [pre_succ]
    refine ⟨?_, ?_, ?_⟩
    · apply List.Nodup.append hnd (List.nodup_singleton _)
      intro z hz hz'
      rw [List.mem_singleton] at hz'
      exact hs.2 (hz' ▸ hz)
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hpos z hz
      · rw [List.mem_singleton] at hz
        rw [hz]
        exact hs.1
    · rw [List.length_append, hlen, List.length_singleton]

theorem a_pos (n : ℕ) : 0 < a n := (step_of_inv (inv n).2.1 (inv n).2.2).1

theorem a_not_mem (n : ℕ) : a n ∉ pre n := (step_of_inv (inv n).2.1 (inv n).2.2).2

theorem a_mem_pre {i j : ℕ} (h : i < j) : a i ∈ pre j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [pre_succ]
    rcases Nat.lt_or_ge i j with h' | h'
    · exact List.mem_append_left _ (ih h')
    · have : i = j := by omega
      subst this
      exact List.mem_append_right _ (List.mem_singleton_self _)

theorem a_inj : Function.Injective a := by
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · have hm := a_mem_pre hij
    rw [h] at hm
    exact a_not_mem j hm
  · have hm := a_mem_pre hji
    rw [← h] at hm
    exact a_not_mem i hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357595.main := by
  intro h1 h2
  refine ⟨a_pos, a_inj, ?_⟩
  intro m hm
  rcases Nat.lt_or_ge 100 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a357595_R1
