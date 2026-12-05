import OMAStatements.S_oeis_a366021
import Mathlib

-- Reduction oeis-a366021.R1 of A366021: a(1) = 1; a(2) = 2; for n > 2, a(n) is the smallest positive number that has not yet appeared that shares a factor with a(n-1) and
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined: if the last term `c` is at least 2, then
  `c * (l.sum + l.length + 2)` is admissible. It is larger than every earlier term, shares the
  factor `c` with the last term, and exceeds `l.length`, so the clause about `a(n - m)` is vacuous
  (`adm_nonempty`). Hence every term after the first two is a new number sharing a factor with the
  previous one, so it is at least 2 again (`step`, `inv`);
* every term is positive (`a_pos`), and since `pre (n + 1) = pre n ++ [a n]`, every earlier term lies
  in the prefix while the new one does not, so `a` is injective (`a_inj`).
Surjectivity is split at 10. `H1`: every `m ≤ 10` occurs; numerically all of them occur among
`a 0, …, a 52`, the largest of which is 70. `H2`: every `m > 10` occurs, the open part.
-/

namespace OMA.R_oeis_a366021_R1

open OMA.S_oeis_a366021

/-- The finite range of the permutation claim: every `m` in `[1, 10]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m ≤ 10 → ∃ n : ℕ, a n = m

/-- The open tail of the permutation claim: every `m > 10` occurs. -/
def H2 : Prop := ∀ m : ℕ, 10 < m → ∃ n : ℕ, a n = m

/-- If the last term is at least 2, the candidate set of `next` is nonempty. -/
theorem adm_nonempty (l : List ℕ) (hlast : 2 ≤ l.getLastD 0) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧
      (m < l.length + 1 → 1 < Nat.gcd m (l.getD (l.length - m) 0))}.Nonempty := by
  set c := l.getLastD 0 with hc
  set s := l.sum + l.length + 2 with hs
  have hcs : 2 * s ≤ c * s := Nat.mul_le_mul_right _ hlast
  refine ⟨c * s, Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_⟩
  · intro hmem
    have := List.le_sum_of_mem hmem
    omega
  · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]
    omega
  · intro h
    omega

theorem pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [a n] := rfl

theorem pre_length (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pre_succ, List.length_append, ih, List.length_singleton]

/-- The new term is positive and unused, and from the second term on it is at least 2. -/
theorem step {n : ℕ} (hlast : 2 ≤ n → 2 ≤ (pre n).getLastD 0) :
    0 < a n ∧ a n ∉ pre n ∧ (1 ≤ n → 2 ≤ a n) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp [a, next, pre]
    · simp [a, next, pre]
  · have hne : pre n ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [pre_length] at this
      simp at this
      omega
    have hne1 : pre n ≠ [1] := by
      intro h0
      have := congrArg List.length h0
      rw [pre_length] at this
      simp at this
      omega
    have hs := Nat.sInf_mem (adm_nonempty (pre n) (hlast h))
    unfold a next
    rw [if_neg hne, if_neg hne1]
    obtain ⟨h1, h2, h3, -⟩ := hs
    refine ⟨h1, h2, fun _ => ?_⟩
    have := Nat.gcd_le_left ((pre n).getLastD 0) h1
    omega

/-- The invariant: no repetitions, positive entries, last entry at least 2 from length 2 on. -/
theorem inv (n : ℕ) : (pre n).Nodup ∧ (∀ z ∈ pre n, 0 < z) ∧
    (2 ≤ n → 2 ≤ (pre n).getLastD 0) := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    obtain ⟨hnd, hpos, hlast⟩ := ih
    obtain ⟨h1, h2, h3⟩ := step hlast
    rw [pre_succ]
    refine ⟨?_, ?_, ?_⟩
    · apply List.Nodup.append hnd (List.nodup_singleton _)
      intro z hz hz'
      rw [List.mem_singleton] at hz'
      exact h2 (hz' ▸ hz)
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hpos z hz
      · rw [List.mem_singleton] at hz
        rw [hz]
        exact h1
    · intro hn
      simp only [List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, Option.getD_some]
      exact h3 (by omega)

theorem a_pos (n : ℕ) : 0 < a n := (step (inv n).2.2).1

theorem a_not_mem (n : ℕ) : a n ∉ pre n := (step (inv n).2.2).2.1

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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366021.main := by
  intro h1 h2
  refine ⟨a_pos, a_inj, ?_⟩
  intro m hm
  rcases Nat.lt_or_ge 10 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a366021_R1
