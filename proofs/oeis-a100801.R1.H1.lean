import OMAReductions.R_oeis_a100801_R1
import Mathlib

-- Step oeis-a100801.R1.H1: hypothesis H1 of reduction oeis-a100801.R1

/-!
Finite range `n ≤ 200`. A fuelled digit sum is proved equal to the sum of `Nat.digits 10`, and a
fuelled search for a positive iterate divisible by `n` is evaluated by the kernel. The helper
`force` matches the new value against `0` so that the kernel passes a numeral to the next step.
-/

namespace OMAa100801H1
open OMA.S_oeis_a100801

def dsum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 10 + dsum f (n / 10)

lemma dsum_eq : ∀ f n, n ≤ f → dsum f n = (Nat.digits 10 n).sum := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [dsum]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [dsum]
    · rw [dsum, if_neg h0, Nat.digits_def' (by norm_num) (by omega), List.sum_cons,
        ih (n / 10) (by omega)]

def stp (x : ℕ) : ℕ := x + dsum x x

lemma stp_eq (x : ℕ) : stp x = digitSumStep x := by
  unfold stp digitSumStep
  rw [dsum_eq x x le_rfl]

def force (y : ℕ) (k : ℕ → Bool) : Bool :=
  match y with
  | 0 => k 0
  | y' + 1 => k (y' + 1)

lemma force_eq (y : ℕ) (k : ℕ → Bool) : force y k = k y := by
  cases y <;> rfl

def srch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, n, x => force (stp x) (fun y => y % n == 0 || srch f n y)

lemma srch_spec : ∀ f n x, srch f n x = true → ∃ k, 0 < k ∧ n ∣ digitSumStep^[k] x := by
  intro f
  induction f with
  | zero => intro n x h; simp [srch] at h
  | succ f ih =>
    intro n x h
    simp only [srch, force_eq, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨1, by norm_num, by
        rw [Function.iterate_one, ← stp_eq]; exact Nat.dvd_of_mod_eq_zero h⟩
    · obtain ⟨k, hk, hd⟩ := ih n (stp x) h
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, ← stp_eq]
      exact hd

set_option maxRecDepth 100000 in
theorem all_ok : (List.range 201).all (fun n => decide (n = 0) || srch 500 n n) = true := by
  decide +kernel

end OMAa100801H1

open OMAa100801H1 in
theorem OMA.solution : OMA.R_oeis_a100801_R1.H1 := by
  unfold OMA.R_oeis_a100801_R1.H1
  intro n h0 h200
  have h := List.all_eq_true.mp all_ok n (List.mem_range.mpr (by omega))
  have hn : srch 500 n n = true := by simpa [show n ≠ 0 by omega] using h
  exact srch_spec 500 n n hn
