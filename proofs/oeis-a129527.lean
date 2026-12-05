import OMAStatements.S_oeis_a129527
import Mathlib

-- Credit: @AkiRA-COM-FP

open OMA.S_oeis_a129527

theorem OMA.solution : type_of% @OMA.S_oeis_a129527.main := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases n with _ | k
  · simp
  rw [a]
  split_ifs with he
  · have := Nat.ordCompl_le ((k + 1) / 2) 2
    have := Nat.ordCompl_div_of_dvd Nat.prime_two (by omega : 2 ∣ k + 1)
    rw [ih _ (by omega) (by omega)]
    unfold oddPart
    omega
  · simp [oddPart, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ k + 1)]
    omega
