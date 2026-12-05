import OMAStatements.S_oeis_a387907
import Mathlib

-- Reduction oeis-a387907.R1 of A387907: for n >= 12, 2^n has an odd decimal digit.
-- Credit: @PieLord757
-- Proved here: 2^n mod 10^5 has period 2500 for n >= 5 (2^2500 = 1 mod 5^5 and 2^5 divides 2^n), and an odd
-- digit among the last five digits is an odd element of Nat.digits 10 (2^n). A kernel check over the 2500
-- residues shows that the last five digits of 2^n already contain an odd digit unless n mod 500 lies in 30
-- classes, so 470 of the 500 classes mod 500 are proved.
-- What is left is those 30 classes mod 500, split as H1 (below 200) and H2 (above 200).
-- Checked by computer: 2^n has an odd digit for every n from 12 to 6000.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a387907_R1

/-- The open classes mod 500 below 200. -/
def H1 : Prop := ∀ n : ℕ, 12 ≤ n →
  n % 500 ∈ [6, 11, 19, 23, 26, 43, 50, 66, 71, 90, 91, 99, 106, 150, 190] →
  ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

/-- The open classes mod 500 above 200. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n →
  n % 500 ∈ [206, 219, 223, 271, 291, 311, 319, 326, 343, 399, 423, 426, 466, 490, 491] →
  ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

/-- An odd digit at any position is an odd element of `Nat.digits 10`. -/
theorem odd_digit (i : ℕ) : ∀ N : ℕ, N / 10 ^ i % 10 % 2 = 1 →
    ∃ d ∈ Nat.digits 10 N, Odd d := by
  induction i with
  | zero =>
    intro N h
    simp only [pow_zero, Nat.div_one] at h
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hN]
    exact ⟨N % 10, List.mem_cons_self, Nat.odd_iff.mpr h⟩
  | succ i ih =>
    intro N h
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    obtain ⟨d, hd, hodd⟩ := ih (N / 10) h
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hN]
    exact ⟨d, List.mem_cons_of_mem _ hd, hodd⟩

theorem p2500 : 2 ^ 2500 % 3125 = 1 := by decide +kernel

/-- 2^a mod 10^5 has period 2500 once a ≥ 5. -/
theorem period (q : ℕ) : ∀ a : ℕ, 5 ≤ a → 2 ^ (a + 2500 * q) % 100000 = 2 ^ a % 100000 := by
  induction q with
  | zero => intro a _; simp
  | succ q ih =>
    intro a ha
    rw [← ih a ha, show a + 2500 * (q + 1) = (a + 2500 * q) + 2500 by ring, pow_add]
    have h32 : 32 ∣ 2 ^ (a + 2500 * q) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num]; exact pow_dvd_pow 2 (by omega)
    obtain ⟨y, hy⟩ := h32
    have ht : 2 ^ 2500 = 1 + 3125 * (2 ^ 2500 / 3125) := by
      have := Nat.div_add_mod (2 ^ 2500) 3125
      rw [p2500] at this
      omega
    rw [ht, hy]
    rw [show 32 * y * (1 + 3125 * (2 ^ 2500 / 3125)) =
      32 * y + 100000 * (y * (2 ^ 2500 / 3125)) by ring]
    exact Nat.add_mul_mod_self_left _ _ _

theorem reduce (n : ℕ) (hn : 5 ≤ n) : 2 ^ n % 100000 = 2 ^ (n % 2500 + 2500) % 100000 := by
  have h1 := period 1 n hn
  have h2 := period (n / 2500) (n % 2500 + 2500) (by omega)
  rw [show n % 2500 + 2500 + 2500 * (n / 2500) = n + 2500 * 1 by omega] at h2
  rw [← h1, h2]

theorem table : ∀ s < 2500,
    2 ^ (s + 2500) % 100000 % 10 % 2 = 1 ∨
    2 ^ (s + 2500) % 100000 / 10 % 10 % 2 = 1 ∨
    2 ^ (s + 2500) % 100000 / 100 % 10 % 2 = 1 ∨
    2 ^ (s + 2500) % 100000 / 1000 % 10 % 2 = 1 ∨
    2 ^ (s + 2500) % 100000 / 10000 % 10 % 2 = 1 ∨
    s % 500 ∈ [6, 11, 19, 23, 26, 43, 50, 66, 71, 90, 91, 99, 106, 150, 190] ∨
    s % 500 ∈ [206, 219, 223, 271, 291, 311, 319, 326, 343, 399, 423, 426, 466, 490, 491] := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387907.main := by
  intro h1 h2 n hn
  have hr := reduce n (by omega)
  have hs : n % 2500 % 500 = n % 500 := by omega
  rcases table (n % 2500) (Nat.mod_lt n (by norm_num)) with h | h | h | h | h | h | h
  · apply odd_digit 0; rw [← hr] at h; rw [pow_zero, Nat.div_one]; generalize 2 ^ n = N at h ⊢; omega
  · apply odd_digit 1; rw [← hr] at h; rw [show (10 : ℕ) ^ 1 = 10 by norm_num]; generalize 2 ^ n = N at h ⊢; omega
  · apply odd_digit 2; rw [← hr] at h; rw [show (10 : ℕ) ^ 2 = 100 by norm_num]; generalize 2 ^ n = N at h ⊢; omega
  · apply odd_digit 3; rw [← hr] at h; rw [show (10 : ℕ) ^ 3 = 1000 by norm_num]; generalize 2 ^ n = N at h ⊢; omega
  · apply odd_digit 4; rw [← hr] at h; rw [show (10 : ℕ) ^ 4 = 10000 by norm_num]; generalize 2 ^ n = N at h ⊢; omega
  · rw [hs] at h; exact h1 n hn h
  · rw [hs] at h; exact h2 n hn h

end OMA.R_oeis_a387907_R1
