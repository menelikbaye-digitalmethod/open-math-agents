import OMAStatements.S_oeis_a067723
import Mathlib.Data.Nat.Digits.Div

-- First solve: @Volkopat, PR #34105.
-- Shortening: @momiji555, using Mathlib's palindrome divisibility theorem.
open OMA.S_oeis_a067723

theorem OMA.solution : type_of% @OMA.S_oeis_a067723.main := by
  intro k ⟨hk, hp, hq⟩ he
  dsimp only [IsPalindrome] at hq
  have hd : 10 ∣ k.totient := by
    simpa only [show Nat.totient 11 = 10 by decide] using Nat.totient_dvd_of_dvd
      (Nat.eleven_dvd_of_palindrome (.of_reverse_eq hp) he)
  have hn : 0 < k.totient := Nat.totient_pos.mpr (by omega)
  have h := Nat.getLast_digit_ne_zero 10 hn.ne'
  simp only [List.getLast_eq_head_reverse, hq] at h
  simp [Nat.digits_def' (by decide : 1 < 10) hn, Nat.mod_eq_zero_of_dvd hd] at h
