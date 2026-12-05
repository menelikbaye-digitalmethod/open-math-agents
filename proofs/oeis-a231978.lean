import OMAStatements.S_oeis_a231978
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open OMA.S_oeis_a231978 in
theorem OMA.solution : type_of% @OMA.S_oeis_a231978.main := by
  refine ⟨29587^2, ⟨by decide, Nat.Prime.not_prime_pow (by decide)⟩, ?_⟩
  rw [← pow_mul]
  refine ⟨by decide, ⟨by decide, Nat.Prime.not_prime_pow (by decide)⟩, by unfold odious; decide, ?_⟩
  intro d _ hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 29587)).1 hd
  interval_cases i <;> unfold odious <;> decide +kernel
