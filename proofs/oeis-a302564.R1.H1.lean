import OMAReductions.R_oeis_a302564_R1
import Mathlib

/-!
Lemoine representations `2 n + 1 = p + 2 q` for `3 ≤ n ≤ 5000`.

For each `n` a prime `q` from a fixed short list works (the least such `q` never exceeds 139).
Primality is decided by trial division up to the square root, and the whole range is checked by
kernel evaluation in blocks of 100.
-/

namespace LemoineRange

private def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => (n % d != 0) && trial n (d + 1) len

private theorem trial_spec (n d len : ℕ) :
    trial n d len = true ↔ ∀ k : ℕ, d ≤ k → k < d + len → ¬ k ∣ n := by
  induction len generalizing d with
  | zero => simp only [trial, add_zero, true_iff]; omega
  | succ len ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ k lo hi
      by_cases eq : k = d
      · simpa [eq] using h
      · exact hs k (by omega) (by omega)
    · intro h
      exact ⟨h d (by omega) (by omega), fun k lo hi => h k (by omega) (by omega)⟩

private def sieve (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 (n.sqrt - 1)

private theorem sieve_spec (n : ℕ) : sieve n = true ↔ n.Prime := by
  simp only [sieve, Bool.and_eq_true, decide_eq_true_eq, trial_spec]
  constructor
  · rintro ⟨hn, h⟩
    by_contra notPrime
    have fac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) notPrime)
    exact h n.minFac fac.two_le (by omega) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun k lo hi => ?_⟩
    have sk := Nat.sqrt_lt_self hp.one_lt
    have : k < n := by omega
    exact (Nat.prime_def_lt'.mp hp).2 k lo this

/-- Does some `q` of the list give a representation of `2 n + 1`? -/
private def good (n : ℕ) : List ℕ → Bool
  | [] => false
  | q :: qs => (decide (2 * q ≤ 2 * n + 1) && sieve q && sieve (2 * n + 1 - 2 * q)) || good n qs

private theorem good_spec (n : ℕ) (l : List ℕ) (h : good n l = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = p + 2 * q := by
  induction l with
  | nil => simp [good] at h
  | cons q qs ih =>
    simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, sieve_spec] at h
    rcases h with ⟨⟨hle, hq⟩, hp⟩ | h
    · exact ⟨2 * n + 1 - 2 * q, q, hp, hq, by omega⟩
    · exact ih h

private def qlist : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97,
    103, 109, 139]

/-- All of `a, a + 1, ..., a + len - 1` have a representation. -/
private def run (a : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => good a qlist && run (a + 1) len

private theorem run_spec (a len : ℕ) (h : run a len = true) (n : ℕ) (lo : a ≤ n)
    (hi : n < a + len) : good n qlist = true := by
  induction len generalizing a with
  | zero => omega
  | succ len ih =>
    simp only [run, Bool.and_eq_true] at h
    by_cases e : n = a
    · rw [e]; exact h.1
    · exact ih (a + 1) h.2 (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked (b : Fin 50) : run (3 + 100 * b.val) 100 = true := by
  fin_cases b <;> decide +kernel

end LemoineRange

open LemoineRange in
theorem OMA.solution : OMA.R_oeis_a302564_R1.H1 := by
  intro n lo hi
  have hb : (n - 3) / 100 < 50 := by omega
  have h := checked ⟨(n - 3) / 100, hb⟩
  exact good_spec n qlist (run_spec _ 100 h n (by dsimp only; omega) (by dsimp only; omega))
