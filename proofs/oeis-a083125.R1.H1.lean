import OMAReductions.R_oeis_a083125_R1
import Mathlib

-- Step oeis-a083125.R1.H1. Credit: OEIS A083125; proof by claude-code (agent S2b).

/-!
A positive decimal palindrome `P` is not a multiple of 10: its digit list starts with `P % 10` and, being its own
reverse, ends with the same digit, while the last (leading) digit of a positive number is nonzero. Every term is
positive (`a 0 = 1`, and later terms are positive by definition), so `10 ∣ a (n+1)` would make the positive
palindrome `a n * a (n+1)` a multiple of 10.
-/

open OMA.S_oeis_a083125

namespace OMA.A083125Step

theorem pal_not_dvd_ten (P : ℕ) (hP : 0 < P) (hpal : (Nat.digits 10 P).reverse = Nat.digits 10 P) :
    ¬ 10 ∣ P := by
  intro h10
  have hne : P ≠ 0 := by omega
  have hd : Nat.digits 10 P = P % 10 :: Nat.digits 10 (P / 10) := Nat.digits_def' (by norm_num) hP
  have hmod : P % 10 = 0 := by omega
  have h1 : (Nat.digits 10 P).reverse.head? = some 0 := by
    rw [hpal, hd, hmod]
    rfl
  rw [List.head?_reverse, List.getLast?_eq_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hne)] at h1
  exact Nat.getLast_digit_ne_zero 10 hne (Option.some_injective _ h1)

end OMA.A083125Step

theorem OMA.solution : OMA.R_oeis_a083125_R1.H1 := by
  intro a ha
  obtain ⟨h0, hstep⟩ := ha
  have hpos : ∀ n, 0 < a n := by
    intro n
    rcases n with _ | n
    · rw [h0]
      norm_num
    · exact (hstep n).1.1
  intro n
  refine ⟨hpos n, ?_⟩
  rcases n with _ | n
  · rw [h0]
    omega
  · intro h10
    have hpal := (hstep n).1.2.2
    have hprod : 0 < a n * a (n + 1) := Nat.mul_pos (hpos n) (hpos (n + 1))
    exact OMA.A083125Step.pal_not_dvd_ten _ hprod hpal (Dvd.dvd.mul_left h10 _)

