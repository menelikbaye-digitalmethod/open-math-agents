import OMAStatements.S_oeis_a037061
import Mathlib

/-!
Reduction oeis-a037061.R1 of A037061 (smallest prime with exactly n digits 4).

Proved here: the whole structural half of the conjecture. Any number `m ≤ 44…4` (`N+1` fours) with
exactly `N` digits 4 is obtained from `44…4` by replacing one 4 by a digit in `{0,1,2,3}`
(lemma `shape`), and a number below `10^N` with `N` digits 4 is `44…4` (lemma `allFours`).
Consequently every prime `p ≤ 44…4 9` (`n+1` fours, then a 9) with exactly `n` fours already has
the conjectured form, so the conjecture is equivalent to a pure size bound.

Left: for every `n` there is a prime with exactly `n` fours not exceeding `44…49`
(`n+1` fours followed by 9); `H1` is this for even `n`, `H2` for odd `n`.
-/

namespace OMA.R_oeis_a037061_R1

open OMA.S_oeis_a037061

/-- For even `n` some prime with exactly `n` fours is at most `44…49` (`n+1` fours). -/
def H1 : Prop := ∀ n : ℕ, Even n →
  ∃ q : ℕ, q.Prime ∧ countDigit 4 q = n ∧ q ≤ (10 ^ (n + 1) / 9) * 40 + 9

/-- For odd `n` some prime with exactly `n` fours is at most `44…49` (`n+1` fours). -/
def H2 : Prop := ∀ n : ℕ, Odd n →
  ∃ q : ℕ, q.Prime ∧ countDigit 4 q = n ∧ q ≤ (10 ^ (n + 1) / 9) * 40 + 9

lemma cnt_zero : countDigit 4 0 = 0 := by simp [countDigit]

lemma cnt_step (m d : ℕ) (hd : d < 10) (hpos : 0 < 10 * m + d) :
    countDigit 4 (10 * m + d) = countDigit 4 m + (if d = 4 then 1 else 0) := by
  have h1 : (10 * m + d) % 10 = d := by omega
  have h2 : (10 * m + d) / 10 = m := by omega
  unfold countDigit
  rw [Nat.digits_def' (by norm_num) hpos, h1, h2, List.count_cons]
  simp

lemma cnt_split (m : ℕ) (hm : 0 < m) :
    countDigit 4 m = countDigit 4 (m / 10) + (if m % 10 = 4 then 1 else 0) := by
  have h := cnt_step (m / 10) (m % 10) (by omega) (by omega)
  have hm' : 10 * (m / 10) + m % 10 = m := by omega
  rw [hm'] at h
  exact h

lemma rep_succ (N : ℕ) : 10 ^ (N + 1) / 9 = 10 * (10 ^ N / 9) + 1 := by
  have h : 10 ^ N % 9 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rw [pow_succ]
  omega

lemma rep_lt (N : ℕ) : 9 * (10 ^ N / 9) + 1 = 10 ^ N := by
  have h : 10 ^ N % 9 = 1 := by
    rw [Nat.pow_mod]; norm_num
  omega

lemma cnt_le : ∀ N m : ℕ, m < 10 ^ N → countDigit 4 m ≤ N := by
  intro N
  induction N with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    rw [this, cnt_zero]
  | succ N ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, cnt_zero]; omega
    · rw [cnt_split m hpos]
      have h1 : m / 10 < 10 ^ N := by
        rw [pow_succ] at hm; omega
      have := ih (m / 10) h1
      split_ifs <;> omega

/-- A number at most `44…4` (`N` fours) with `N` digits 4 is `44…4`. -/
lemma allFours : ∀ N m : ℕ, m ≤ 10 ^ N / 9 * 4 → countDigit 4 m = N → m = 10 ^ N / 9 * 4 := by
  intro N
  induction N with
  | zero =>
    intro m hm _
    norm_num at hm
    rw [hm]; norm_num
  | succ N ih =>
    intro m hm hc
    have hrs := rep_succ N
    have hrl := rep_lt N
    rw [hrs] at hm ⊢
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, cnt_zero] at hc; omega
    · rw [cnt_split m hpos] at hc
      have hle := cnt_le N (m / 10) (by omega)
      by_cases hd : m % 10 = 4
      · rw [if_pos hd] at hc
        have := ih (m / 10) (by omega) (by omega)
        omega
      · rw [if_neg hd] at hc
        omega

/-- A number at most `44…4` (`N+1` fours) with exactly `N` digits 4 is `44…4` with one 4 lowered. -/
lemma shape : ∀ N m : ℕ, m ≤ 10 ^ (N + 1) / 9 * 4 → countDigit 4 m = N →
    ∃ j c : ℕ, j ≤ N ∧ c < 4 ∧ m + (4 - c) * 10 ^ j = 10 ^ (N + 1) / 9 * 4 := by
  intro N
  induction N with
  | zero =>
    intro m hm hc
    norm_num at hm
    have h4 : countDigit 4 4 = 1 := by
      have := cnt_step 0 4 (by norm_num) (by norm_num)
      simpa [cnt_zero] using this
    have hm4 : m ≠ 4 := by
      rintro rfl
      rw [h4] at hc; omega
    have hg : 10 ^ (0 + 1) / 9 * 4 = 4 := by norm_num
    refine ⟨0, m, le_refl _, by omega, ?_⟩
    show m + (4 - m) * 10 ^ 0 = 10 ^ (0 + 1) / 9 * 4
    rw [hg, pow_zero]
    omega
  | succ N ih =>
    intro m hm hc
    have hrs := rep_succ (N + 1)
    rw [hrs] at hm ⊢
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, cnt_zero] at hc; omega
    · rw [cnt_split m hpos] at hc
      by_cases hd : m % 10 = 4
      · rw [if_pos hd] at hc
        obtain ⟨j, c, hj, hc4, he⟩ := ih (m / 10) (by omega) (by omega)
        refine ⟨j + 1, c, by omega, hc4, ?_⟩
        have hp : (4 - c) * 10 ^ (j + 1) = 10 * ((4 - c) * 10 ^ j) := by
          rw [pow_succ]; ring
        rw [hp]
        omega
      · rw [if_neg hd] at hc
        have := allFours (N + 1) (m / 10) (by omega) (by omega)
        refine ⟨0, m % 10, by omega, by omega, ?_⟩
        rw [pow_zero]
        omega

lemma core (n p : ℕ) (hl : IsLeastPrimeWithDigits 4 n p)
    (hq : ∃ q : ℕ, q.Prime ∧ countDigit 4 q = n ∧ q ≤ (10 ^ (n + 1) / 9) * 40 + 9) :
    ∃ b k c : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 4 ∧
      p + (4 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 40 + b := by
  obtain ⟨hp, hc, hmin⟩ := hl
  obtain ⟨q, hqp, hqc, hqle⟩ := hq
  have hpq : p ≤ q := by
    by_contra hlt
    exact hmin q (by omega) hqp hqc
  have h2 : ¬ 2 ∣ p ∨ p = 2 := by
    by_cases h : 2 ∣ p
    · right
      rcases (Nat.dvd_prime hp).1 h with h1 | h1 <;> omega
    · left; exact h
  have hd4 : p % 10 ≠ 4 := by omega
  have hd0 : p % 10 ≠ 0 := by omega
  have hpos : 0 < p := hp.pos
  rw [cnt_split p hpos, if_neg hd4] at hc
  obtain ⟨j, c, hj, hc4, he⟩ := shape n (p / 10) (by omega) (by omega)
  refine ⟨p % 10, j + 1, c, by omega, by omega, by omega, by omega, hc4, ?_⟩
  have hpw : (4 - c) * 10 ^ (j + 1) = 10 * ((4 - c) * 10 ^ j) := by
    rw [pow_succ]; ring
  rw [hpw]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037061.main := by
  intro h1 h2 n p hl
  rcases Nat.even_or_odd n with he | ho
  · exact core n p hl (h1 n he)
  · exact core n p hl (h2 n ho)

end OMA.R_oeis_a037061_R1
