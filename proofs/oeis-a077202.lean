import OMAStatements.S_oeis_a077202

-- Problem: A077202 disproof: 5 occurs at most once since 10x+5 prime forces x = 0
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a077202.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A077202

open OMA.S_oeis_a077202

noncomputable def state (n : ℕ) : ℕ × Finset ℕ :=
  Nat.iterate step n (1, ∅)

theorem state_succ (n : ℕ) : state (n + 1) = step (state n) := by
  exact Function.iterate_succ_apply' step n (1, ∅)

theorem used_mono : Monotone (fun n => (state n).2) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [state_succ]
  exact Finset.subset_insert _ _

theorem concat_five_of_prime (x : ℕ) (hp : (concat10 x 5).Prime) :
    concat10 x 5 = 5 := by
  have hlen : (Nat.digits 10 5).length = 1 := by decide
  have hfactor : concat10 x 5 = 5 * (2 * x + 1) := by
    rw [concat10, hlen]
    ring
  have hd : 5 ∣ concat10 x 5 := ⟨2 * x + 1, hfactor⟩
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · exact h.symm

theorem five_transition (n : ℕ) (h : a (n + 1) = 5) :
    5 ∉ (state n).2 ∧ 5 ∈ (state (n + 1)).2 := by
  let s : Set ℕ := {m | 1 ≤ m ∧ (concat10 (state n).1 m).Prime ∧
    concat10 (state n).1 m ∉ (state n).2}
  change (state (n + 1)).1 = 5 at h
  rw [state_succ] at h ⊢
  change sInf s = 5 at h
  have hne : s.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty] at h
    omega
  have hmem := Nat.sInf_mem hne
  rw [h] at hmem
  change 1 ≤ 5 ∧ (concat10 (state n).1 5).Prime ∧
    concat10 (state n).1 5 ∉ (state n).2 at hmem
  have heq := concat_five_of_prime _ hmem.2.1
  constructor
  · simpa only [heq] using hmem.2.2
  · change 5 ∈ insert (concat10 (state n).1 (sInf s)) (state n).2
    rw [h, heq]
    exact Finset.mem_insert_self _ _

theorem five_no_later {i j : ℕ} (hlt : i < j) (hi : a i = 5) (hj : a j = 5) :
    False := by
  cases i with
  | zero => exact (by decide : a 0 ≠ 5) hi
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      exact (five_transition j hj).1 (used_mono (by omega : i + 1 ≤ j)
        (five_transition i hi).2)

theorem five_indices_subsingleton : ({n : ℕ | a n = 5} : Set ℕ).Subsingleton := by
  intro i hi j hj
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (five_no_later hij hi hj).elim
  · exact hij
  · exact (five_no_later hji hj hi).elim

end A077202

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a077202.main) := by
  intro h
  exact h 5 (by decide) (by decide) A077202.five_indices_subsingleton.finite
