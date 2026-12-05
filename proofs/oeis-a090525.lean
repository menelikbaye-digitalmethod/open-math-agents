import OMAStatements.S_oeis_a090525
import Mathlib

open OMA.S_oeis_a090525

theorem OMA.solution : type_of% @OMA.S_oeis_a090525.main := by
  intro n hn hz
  have h4 : 4 ≤ n ^ n := calc
    4 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    _ ≤ n ^ n := Nat.pow_le_pow_right (by omega) hn
  have hq : n ^ n / (n ^ n / 2) = 2 :=
    (Nat.div_eq_iff (by omega)).2 (by omega)
  have h : ∃ k : ℕ, (n ^ n / k).Prime :=
    ⟨n ^ n / 2, by rw [hq]; exact Nat.prime_two⟩
  have hp : (n ^ n / a n).Prime := Nat.sInf_mem h
  exact Nat.not_prime_zero (by simpa [hz] using hp)
