import OMAStatements.S_oeis_a027174
import Mathlib

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a027174 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027174.main := by
  have hc : ∀ j : ℕ, (Nat.centralBinom (j + 1) : ℚ) =
      2 * (2 * j + 1) / (j + 1) * Nat.centralBinom j := by
    intro j
    have h := Nat.succ_mul_centralBinom_succ j
    have h' : ((j : ℚ) + 1) * Nat.centralBinom (j + 1) = 2 * (2 * j + 1) * Nat.centralBinom j := by
      exact_mod_cast h
    field_simp
    linarith
  have hL : ∀ j : ℕ, ((2 * j + 4).choose j : ℚ) =
      Nat.centralBinom (j + 2) * ((j + 2) * (j + 1)) / ((j + 3) * (j + 4)) := by
    intro j
    have h1 := Nat.choose_succ_right_eq (2 * j + 4) j
    have h2 := Nat.choose_succ_right_eq (2 * j + 4) (j + 1)
    rw [show 2 * j + 4 - j = j + 4 by omega] at h1
    rw [show 2 * j + 4 - (j + 1) = j + 3 by omega] at h2
    have h1' : ((2 * j + 4).choose (j + 1) : ℚ) * (j + 1) = ((2 * j + 4).choose j : ℚ) * (j + 4) := by
      exact_mod_cast h1
    have h2' : ((2 * j + 4).choose (j + 1 + 1) : ℚ) * (j + 1 + 1) =
        ((2 * j + 4).choose (j + 1) : ℚ) * (j + 3) := by
      exact_mod_cast h2
    have hcen : ((2 * j + 4).choose (j + 1 + 1) : ℚ) = Nat.centralBinom (j + 2) := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (j + 2) = 2 * j + 4 by ring]
    rw [hcen] at h2'
    have : ((2 * j + 4).choose (j + 1) : ℚ) =
        Nat.centralBinom (j + 2) * (j + 2) / (j + 3) := by
      field_simp; linarith
    rw [this] at h1'
    field_simp at h1'
    rw [eq_div_iff (by positivity)]
    linear_combination -h1'
  have hP : ∀ n : ℕ, ((2 * n + 5).choose n : ℚ) + ((2 * n + 5).choose (n + 1) : ℚ) =
      ((2 * (n + 1) + 4).choose (n + 1) : ℚ) := by
    intro n
    rw [show 2 * (n + 1) + 4 = (2 * n + 5) + 1 by ring, Nat.choose_succ_succ (2 * n + 5) n]
    push_cast; ring
  have ha : ∀ n : ℕ, (a n : ℚ) =
      2 * (Nat.centralBinom (n + 3) * ((n + 3) * (n + 2)) / ((n + 4) * (n + 5))) +
        Nat.centralBinom (n + 2) * ((n + 2) * (n + 1)) / ((n + 3) * (n + 4)) - 4 := by
    intro n
    simp only [a]
    push_cast
    have e : ((2 * n + 6).choose (n + 1) : ℚ) = ((2 * (n + 1) + 4).choose (n + 1) : ℚ) := by
      rw [show 2 * (n + 1) + 4 = 2 * n + 6 by ring]
    rw [add_assoc (((2 * n + 6).choose (n + 1) : ℕ) : ℚ), hP, e, hL, hL]
    push_cast
    ring_nf
  intro n
  simp only
  qify
  rw [ha, ha, ha, hc (n + 4), hc (n + 3), hc (n + 2)]
  push_cast
  field_simp
  ring
