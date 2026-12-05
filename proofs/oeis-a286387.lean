import OMAStatements.S_oeis_a286387
import Mathlib

open OMA.S_oeis_a286387

theorem OMA.stern_two_mul286387 (m : ℕ) : stern (2 * m) = stern m := by
  rcases m with _ | k
  · rfl
  · rw [show 2 * (k + 1) = 2 * k + 2 by ring, stern, if_pos (by omega), show (2 * k + 2) / 2 = k + 1 by omega]

theorem OMA.stern_four_pow286387 (e x : ℕ) : stern ((2 ^ e) ^ 2 * x) = stern x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show (2 ^ (e + 1)) ^ 2 * x = 2 * (2 * ((2 ^ e) ^ 2 * x)) by ring, OMA.stern_two_mul286387, OMA.stern_two_mul286387, ih]

theorem OMA.odd_part286387 (i : ℕ) (hi : i ≠ 0) :
    ∃ o : ℕ, Odd o ∧ a i = stern (o ^ 2) ∧ A103391 (1 + i) = (o + 3) / 2 := by
  obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hi
  refine ⟨o, ho, by rw [a, mul_pow, OMA.stern_four_pow286387], ?_⟩
  rw [A103391, if_neg (by omega), Nat.add_sub_cancel_left, padicValNat.mul (by positivity) ho.pos.ne',
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ho.not_two_dvd_nat, add_zero,
    Nat.mul_div_cancel_left o (by positivity)]

theorem OMA.solution : type_of% @OMA.S_oeis_a286387.main := by
  intro i j h
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · obtain ⟨o, ⟨t, rfl⟩, -, h2⟩ := OMA.odd_part286387 j hj
    rw [h2] at h
    simp [A103391] at h <;> omega
  · obtain ⟨o, ⟨t, rfl⟩, -, h2⟩ := OMA.odd_part286387 i hi
    rw [h2] at h
    simp [A103391] at h <;> omega
  · obtain ⟨o, ⟨t, rfl⟩, h1, h2⟩ := OMA.odd_part286387 i hi
    obtain ⟨o', ⟨t', rfl⟩, h1', h2'⟩ := OMA.odd_part286387 j hj
    rw [h2, h2'] at h
    rw [h1, h1', show t = t' by omega]
