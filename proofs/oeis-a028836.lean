import OMAStatements.S_oeis_a028836
import Mathlib

-- Problem: A028836, iterated sum of digits of n is a power of 2.
-- Upstream: formal-conjectures statements/oeis-a028836.lean (declaration OMA.S_oeis_a028836.main)
-- Original proof: @ivillar. The direct count of residue classes is due to @koganei.
-- Proof: the iterated digit sum of n >= 1 is the digital root 1 + (n-1) mod 9, so the terms are
-- the numbers congruent to 1, 2, 4, 8 modulo 9, i.e. a(m+1) = 9 (m / 4) + [1, 2, 4, 8] (m mod 4);
-- then a(n+4) = a(n) + 9 gives the recurrence and the generating function.

namespace OMA.P_oeis_a028836

open OMA.S_oeis_a028836 PowerSeries

theorem digitSum_lt (m : ℕ) (hm : 10 ≤ m) : digitSum m < m := by
  unfold digitSum
  rw [show m = m % 10 + 10 * (m / 10) from (Nat.mod_add_div m 10).symm,
    Nat.digits_add 10 (by norm_num) _ _ (Nat.mod_lt _ (by norm_num)) (Or.inr (by omega)),
    List.sum_cons]
  have := Nat.digit_sum_le 10 (m / 10)
  omega

theorem digitSum_small (m : ℕ) (hm : m < 10) : digitSum m = m := by
  unfold digitSum
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · rw [Nat.digits_of_lt 10 m (by omega) hm]
    simp

theorem digitSum_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ digitSum m := by
  unfold digitSum
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have h1 := Nat.getLast_digit_ne_zero 10 (show m ≠ 0 by omega)
  have h2 := List.le_sum_of_mem (List.getLast_mem hne)
  omega

theorem digitSum_mod (m : ℕ) : digitSum m % 9 = m % 9 :=
  (Nat.modEq_nine_digits_sum m).symm

/-- The digital root of a positive number. -/
def dr (m : ℕ) : ℕ := 1 + (m - 1) % 9

theorem iterate_eq : ∀ k m : ℕ, 1 ≤ m → m ≤ k + 9 → digitSum^[k] m = dr m := by
  intro k
  induction k with
  | zero =>
    intro m h1 h2
    simp only [Function.iterate_zero, id_eq, dr]
    omega
  | succ k ih =>
    intro m h1 h2
    by_cases hm : m < 10
    · rw [Function.iterate_fixed (digitSum_small m hm)]
      unfold dr
      omega
    · rw [Function.iterate_succ_apply]
      have hlt := digitSum_lt m (by omega)
      have hpos := digitSum_pos m h1
      rw [ih (digitSum m) hpos (by omega)]
      unfold dr
      have := digitSum_mod m
      omega

private def good (n : ℕ) : Prop := n % 9 ∈ ({1, 2, 4, 8} : Finset ℕ)

private instance : DecidablePred good := fun n => inferInstanceAs (Decidable (n % 9 ∈ ({1, 2, 4, 8} : Finset ℕ)))

private lemma isTerm_good (n : ℕ) : IsTerm n ↔ good n := by
  by_cases hn : n = 0
  · subst n
    simp [IsTerm, good]
  have root := iterate_eq n n (by omega) (by omega)
  simp only [IsTerm, Nat.pos_of_ne_zero hn, true_and, iteratedDigitSum, root, dr]
  have small : 1 + (n-1) % 9 < 10 := by omega
  constructor
  · rintro ⟨k, hk⟩
    have bound : k < 4 := by
      by_contra! he
      have := Nat.pow_le_pow_right (by decide : 0 < 2) he
      omega
    interval_cases k <;> simp [good] <;> omega
  · simp only [good, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h)
    all_goals first | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ |
            exact ⟨2, by omega⟩ | exact ⟨3, by omega⟩

/-- Separate the complete blocks from the final partial block. -/
private lemma blockCount (q r : ℕ) : Nat.count good (9 * q + r) = 4 * q + Nat.count good r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 9 * (q + 1) + r = 9 + (9 * q + r) by omega, Nat.count_add]
    have shift : Nat.count (fun k => good (9 + k)) (9 * q + r) = Nat.count good (9 * q + r) := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      ext j
      simp [good, Nat.add_mod_left]
    rw [shift, ih, show Nat.count good 9 = 4 by decide]
    omega

/-- Within each block of nine the successive residues are 2⁰, 2¹, 2², 2³. -/
theorem a_succ (m : ℕ) : a (m + 1) = 9 * (m / 4) + 2 ^ (m % 4) := by
  have rlt := Nat.mod_lt m (by decide : 0 < 4)
  have partialCount (r : ℕ) (hr : r < 4) : Nat.count good (2 ^ r) = r ∧ good (2 ^ r) := by
    interval_cases r <;> decide
  obtain ⟨count, mem⟩ := partialCount _ rlt
  have member : good (9 * (m / 4) + 2 ^ (m % 4)) := by
    simpa [good] using mem
  have rank := blockCount (m / 4) (2 ^ (m % 4))
  rw [count] at rank
  have pred : IsTerm = good := funext fun n => propext (isTerm_good n)
  simp only [a, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, pred]
  convert Nat.nth_count member using 2
  omega

theorem shift (n : ℕ) (hn : 1 ≤ n) : a (n + 4) = a n + 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show k + 1 + 4 = (k + 4) + 1 by omega, a_succ, a_succ]
  simp [Nat.add_div_right, Nat.add_mod_right]
  omega

theorem part2 (n : ℕ) (hn : 5 < n) : (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have h₁ := shift (k + 1) (by omega)
  have h₂ := shift (k + 2) (by omega)
  simp +arith at h₁ h₂ ⊢
  omega

theorem a_vals : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 8 ∧ a 5 = 10 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [a_succ]; rfl)

theorem part1 : mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2)) =
      X * (1 + X + 2 * X ^ 2 + 4 * X ^ 3 + X ^ 4) := by
  have hden : ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) : PowerSeries ℤ) =
      1 - X ^ 1 - X ^ 4 + X ^ 5 := by
    ring
  have hnum : (X * (1 + X + 2 * X ^ 2 + 4 * X ^ 3 + X ^ 4) : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 2 + C (2 : ℤ) * X ^ 3 + C (4 : ℤ) * X ^ 4 +
      C (1 : ℤ) * X ^ 5 := by
    simp only [map_ofNat, map_one]
    ring
  rw [hden, hnum]
  ext n
  rw [mul_add, mul_sub, mul_sub, mul_one, map_add, map_sub, map_sub, coeff_mul_X_pow',
    coeff_mul_X_pow', coeff_mul_X_pow']
  simp only [map_add, coeff_C_mul_X_pow, coeff_mk]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := a_vals
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5]
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [part2 n (by omega)]

end OMA.P_oeis_a028836

theorem OMA.solution : type_of% @OMA.S_oeis_a028836.main :=
  ⟨OMA.P_oeis_a028836.part1, OMA.P_oeis_a028836.part2⟩
