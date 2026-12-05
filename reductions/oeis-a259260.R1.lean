import OMAStatements.S_oeis_a259260

-- Reduction oeis-a259260.R1 of A259260: With a(1) = 1, a(n) is the smallest number not already in the sequence such that the arithmetic mean of two neighboring terms is a
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A259260: step structure and the open surjectivity core

* `H1` (provable, the step structure): every new term `a (n + 2)` is positive and not among the
  earlier terms `pre n`. With `x` the last term, `2 s ^ 2 - x` is admissible for `s` large.
* `H2` (open core): every odd number occurs.

`main`:
* A positive `sInf` means a nonempty candidate set, so `a (n + 1) + a (n + 2) = 2 s ^ 2`. Hence
  every term is odd, by induction from `a 1 = 1` (`MapsTo`).
* `InjOn` holds because `a i ∈ pre n` for `1 ≤ i ≤ n + 1` while `a (n + 2) ∉ pre n`.
* `SurjOn` is `H2`.

This follows fleet worker 1's reduction of `oeis-a373323` (PR #144173).
-/

namespace OMA.R_oeis_a259260_R1

open OMA.S_oeis_a259260

/-- The step structure: every new term is positive and has not occurred before. -/
def H1 : Prop := ∀ n : ℕ, 0 < a (n + 2) ∧ a (n + 2) ∉ pre n

/-- The open core: every odd number occurs. -/
def H2 : Prop := ∀ m : ℕ, Odd m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

lemma a_succ_succ (n : ℕ) :
    a (n + 2) = sInf {m : ℕ | 0 < m ∧ m ∉ pre n ∧ ∃ s : ℕ, (pre n).getLastD 0 + m = 2 * s ^ 2} := by
  show (pre n ++ [_]).getLastD 0 = _
  rw [List.getLastD_concat]

lemma pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [a (n + 2)] := by
  rw [a_succ_succ]
  rfl

lemma last_pre (n : ℕ) : (pre n).getLastD 0 = a (n + 1) := rfl

lemma a_one : a 1 = 1 := rfl

lemma mem_pre : ∀ j i, 1 ≤ i → i ≤ j + 1 → a i ∈ pre j := by
  intro j
  induction j with
  | zero =>
    intro i hi hij
    obtain rfl : i = 1 := by omega
    rw [a_one]
    exact List.mem_singleton_self 1
  | succ j ih =>
    intro i hi hij
    rw [pre_succ]
    rcases Nat.lt_or_ge i (j + 2) with h | h
    · exact List.mem_append_left _ (ih i hi (by omega))
    · obtain rfl : i = j + 2 := by omega
      exact List.mem_append_right _ (List.mem_singleton_self _)

lemma step_rel (h1 : H1) (n : ℕ) : ∃ s : ℕ, a (n + 1) + a (n + 2) = 2 * s ^ 2 := by
  have hpos := (h1 n).1
  rw [a_succ_succ] at hpos ⊢
  have hmem := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
  obtain ⟨s, hs⟩ := hmem.2.2
  exact ⟨s, by rw [← last_pre]; exact hs⟩

lemma odd_a (h1 : H1) : ∀ n, Odd (a (n + 1)) := by
  intro n
  induction n with
  | zero => rw [a_one]; decide
  | succ n ih =>
    show Odd (a (n + 2))
    obtain ⟨s, hs⟩ := step_rel h1 n
    rw [Nat.odd_iff] at ih ⊢
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259260.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, fun i hi j hj hij => ?_, fun m hm => ?_⟩
  · have hn' : 1 ≤ n := hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact odd_a h1 k
  · have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    by_contra hne
    have key : ∀ x y, 1 ≤ x → x < y → a x ≠ a y := by
      intro x y hx hxy
      obtain ⟨n, rfl⟩ : ∃ n, y = n + 2 := ⟨y - 2, by omega⟩
      intro heq
      have hmem := mem_pre n x hx (by omega)
      rw [heq] at hmem
      exact (h1 n).2 hmem
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key i j hi' h hij
    · exact key j i hj' h hij.symm
  · obtain ⟨n, hn, e⟩ := h2 m hm
    exact ⟨n, hn, e⟩

end OMA.R_oeis_a259260_R1
