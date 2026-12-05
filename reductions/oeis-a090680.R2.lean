import OMAStatements.S_oeis_a090680
import Mathlib

/-! # Reduction oeis-a090680.R2: table up to 1000, the prime case, and the composite tail

The conjecture A090680: for every `n ≥ 2` there is a prime strictly between `n` and
`n + A033677 n`, where `A033677 n` is the smallest divisor of `n` at least `√n`.

Proved in this file:

* every `n` with `2 ≤ n ≤ 1000` (explicit prime witness for each `n`, a finite table);
* every prime `n` (Bertrand's postulate: `A033677 n = n`, then a prime in `(n, 2n)`).

Remaining, the two hypotheses: `n > 1000` and `n` composite, split by parity.

The table entries use one of two sufficient lower bounds for `A033677 n`:

* `g * g < n` for `g = p - n` and `p` a prime above `n`: no divisor `c` of `n` with
  `c * c ≥ n` can have `c ≤ g`, hence `g < A033677 n` and `p = n + g < n + A033677 n`;
* the general `A033677_gt`, with the divisors `c ≤ g` checked by `decide`. -/

namespace OMA.R_oeis_a090680_R2

open OMA.S_oeis_a090680

/-- If `g * g < n` then `g` is below `A033677 n`. -/
lemma A033677_gt_sq {n g : ℕ} (h : g * g < n) : g < A033677 n := by
  have hne : ({d : ℕ | d ∣ n ∧ n ≤ d * d}).Nonempty := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · omega
    · exact ⟨n, dvd_rfl, by nlinarith⟩
  by_contra hle
  push_neg at hle
  have hmem : A033677 n ∈ ({d : ℕ | d ∣ n ∧ n ≤ d * d}) := Nat.sInf_mem hne
  have h1 : n ≤ A033677 n * A033677 n := hmem.2
  have h2 : A033677 n * A033677 n ≤ g * g := Nat.mul_le_mul hle hle
  omega

/-- If no divisor `c ≤ g` of `n` has `c * c ≥ n`, then `g < A033677 n`. -/
lemma A033677_gt {n g : ℕ} (h : ∀ c, c ≤ g → c ∣ n → c * c < n) : g < A033677 n := by
  have hne : ({d : ℕ | d ∣ n ∧ n ≤ d * d}).Nonempty := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact ⟨0, dvd_rfl, by simp⟩
    · exact ⟨n, dvd_rfl, by nlinarith⟩
  by_contra hle
  push_neg at hle
  have hmem : A033677 n ∈ ({d : ℕ | d ∣ n ∧ n ≤ d * d}) := Nat.sInf_mem hne
  have h1 : n ≤ A033677 n * A033677 n := hmem.2
  have h2 : A033677 n * A033677 n < n := h (A033677 n) hle hmem.1
  omega

/-- Finite version of `A033677_gt`: the divisors are checked as elements of `Fin (g+1)`. -/
lemma A033677_gt_fin {n g : ℕ}
    (h : ∀ c : Fin (g+1), (c:ℕ) ∣ n → (c:ℕ) * (c:ℕ) < n) : g < A033677 n := by
  apply A033677_gt
  intro c hc hdvd
  exact h ⟨c, by omega⟩ hdvd

/-- `A033677 n = n` when `n` is prime. -/
lemma A033677_prime {n : ℕ} (hn : n.Prime) : A033677 n = n := by
  have hn2 : 2 ≤ n := hn.two_le
  have hle : A033677 n ≤ n := Nat.sInf_le ⟨dvd_rfl, by nlinarith⟩
  have hge : n ≤ A033677 n := by
    by_contra hlt
    push_neg at hlt
    have hne : ({d : ℕ | d ∣ n ∧ n ≤ d * d}).Nonempty :=
      ⟨n, dvd_rfl, by nlinarith⟩
    have hmem : A033677 n ∈ ({d : ℕ | d ∣ n ∧ n ≤ d * d}) := Nat.sInf_mem hne
    rcases hn.eq_one_or_self_of_dvd (A033677 n) hmem.1 with h1 | h1
    · have h2 := hmem.2
      rw [h1] at h2
      omega
    · omega
  omega

/-- The case `n` prime, for every prime `n` (Bertrand's postulate). -/
lemma prime_case {n : ℕ} (hn : n.Prime) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + A033677 n := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne_zero
  have hd : A033677 n = n := A033677_prime hn
  refine ⟨p, hp, hlt, ?_⟩
  rw [hd]
  have hne : p ≠ 2 * n := by
    rintro rfl
    have h2 := hn.two_le
    rcases hp.eq_one_or_self_of_dvd 2 ⟨n, by ring⟩ with h | h <;> omega
  omega

lemma tbl_2 : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < 2 + OMA.S_oeis_a090680.A033677 2 :=
  ⟨3, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 2 :=
      A033677_gt_sq (n := 2) (g := 1) (by norm_num)
    omega⟩

lemma tbl_3 : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p < 3 + OMA.S_oeis_a090680.A033677 3 :=
  ⟨5, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 3 :=
      A033677_gt_fin (n := 3) (g := 2) (by decide)
    omega⟩

lemma tbl_4 : ∃ p : ℕ, p.Prime ∧ 4 < p ∧ p < 4 + OMA.S_oeis_a090680.A033677 4 :=
  ⟨5, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 4 :=
      A033677_gt_sq (n := 4) (g := 1) (by norm_num)
    omega⟩

lemma tbl_5 : ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p < 5 + OMA.S_oeis_a090680.A033677 5 :=
  ⟨7, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 5 :=
      A033677_gt_sq (n := 5) (g := 2) (by norm_num)
    omega⟩

lemma tbl_6 : ∃ p : ℕ, p.Prime ∧ 6 < p ∧ p < 6 + OMA.S_oeis_a090680.A033677 6 :=
  ⟨7, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 6 :=
      A033677_gt_sq (n := 6) (g := 1) (by norm_num)
    omega⟩

lemma tbl_7 : ∃ p : ℕ, p.Prime ∧ 7 < p ∧ p < 7 + OMA.S_oeis_a090680.A033677 7 :=
  ⟨11, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 7 :=
      A033677_gt_fin (n := 7) (g := 4) (by decide)
    omega⟩

lemma tbl_8 : ∃ p : ℕ, p.Prime ∧ 8 < p ∧ p < 8 + OMA.S_oeis_a090680.A033677 8 :=
  ⟨11, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 8 :=
      A033677_gt_fin (n := 8) (g := 3) (by decide)
    omega⟩

lemma tbl_9 : ∃ p : ℕ, p.Prime ∧ 9 < p ∧ p < 9 + OMA.S_oeis_a090680.A033677 9 :=
  ⟨11, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 9 :=
      A033677_gt_sq (n := 9) (g := 2) (by norm_num)
    omega⟩

lemma tbl_10 : ∃ p : ℕ, p.Prime ∧ 10 < p ∧ p < 10 + OMA.S_oeis_a090680.A033677 10 :=
  ⟨11, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 10 :=
      A033677_gt_sq (n := 10) (g := 1) (by norm_num)
    omega⟩

lemma tbl_11 : ∃ p : ℕ, p.Prime ∧ 11 < p ∧ p < 11 + OMA.S_oeis_a090680.A033677 11 :=
  ⟨13, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 11 :=
      A033677_gt_sq (n := 11) (g := 2) (by norm_num)
    omega⟩

lemma tbl_12 : ∃ p : ℕ, p.Prime ∧ 12 < p ∧ p < 12 + OMA.S_oeis_a090680.A033677 12 :=
  ⟨13, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 12 :=
      A033677_gt_sq (n := 12) (g := 1) (by norm_num)
    omega⟩

lemma tbl_13 : ∃ p : ℕ, p.Prime ∧ 13 < p ∧ p < 13 + OMA.S_oeis_a090680.A033677 13 :=
  ⟨17, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 13 :=
      A033677_gt_fin (n := 13) (g := 4) (by decide)
    omega⟩

lemma tbl_14 : ∃ p : ℕ, p.Prime ∧ 14 < p ∧ p < 14 + OMA.S_oeis_a090680.A033677 14 :=
  ⟨17, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 14 :=
      A033677_gt_sq (n := 14) (g := 3) (by norm_num)
    omega⟩

lemma tbl_15 : ∃ p : ℕ, p.Prime ∧ 15 < p ∧ p < 15 + OMA.S_oeis_a090680.A033677 15 :=
  ⟨17, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 15 :=
      A033677_gt_sq (n := 15) (g := 2) (by norm_num)
    omega⟩

lemma tbl_16 : ∃ p : ℕ, p.Prime ∧ 16 < p ∧ p < 16 + OMA.S_oeis_a090680.A033677 16 :=
  ⟨17, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 16 :=
      A033677_gt_sq (n := 16) (g := 1) (by norm_num)
    omega⟩

lemma tbl_17 : ∃ p : ℕ, p.Prime ∧ 17 < p ∧ p < 17 + OMA.S_oeis_a090680.A033677 17 :=
  ⟨19, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 17 :=
      A033677_gt_sq (n := 17) (g := 2) (by norm_num)
    omega⟩

lemma tbl_18 : ∃ p : ℕ, p.Prime ∧ 18 < p ∧ p < 18 + OMA.S_oeis_a090680.A033677 18 :=
  ⟨19, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 18 :=
      A033677_gt_sq (n := 18) (g := 1) (by norm_num)
    omega⟩

lemma tbl_19 : ∃ p : ℕ, p.Prime ∧ 19 < p ∧ p < 19 + OMA.S_oeis_a090680.A033677 19 :=
  ⟨23, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 19 :=
      A033677_gt_sq (n := 19) (g := 4) (by norm_num)
    omega⟩

lemma tbl_20 : ∃ p : ℕ, p.Prime ∧ 20 < p ∧ p < 20 + OMA.S_oeis_a090680.A033677 20 :=
  ⟨23, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 20 :=
      A033677_gt_sq (n := 20) (g := 3) (by norm_num)
    omega⟩

lemma tbl_21 : ∃ p : ℕ, p.Prime ∧ 21 < p ∧ p < 21 + OMA.S_oeis_a090680.A033677 21 :=
  ⟨23, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 21 :=
      A033677_gt_sq (n := 21) (g := 2) (by norm_num)
    omega⟩

lemma tbl_22 : ∃ p : ℕ, p.Prime ∧ 22 < p ∧ p < 22 + OMA.S_oeis_a090680.A033677 22 :=
  ⟨23, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 22 :=
      A033677_gt_sq (n := 22) (g := 1) (by norm_num)
    omega⟩

lemma tbl_23 : ∃ p : ℕ, p.Prime ∧ 23 < p ∧ p < 23 + OMA.S_oeis_a090680.A033677 23 :=
  ⟨29, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 23 :=
      A033677_gt_fin (n := 23) (g := 6) (by decide)
    omega⟩

lemma tbl_24 : ∃ p : ℕ, p.Prime ∧ 24 < p ∧ p < 24 + OMA.S_oeis_a090680.A033677 24 :=
  ⟨29, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 24 :=
      A033677_gt_fin (n := 24) (g := 5) (by decide)
    omega⟩

lemma tbl_25 : ∃ p : ℕ, p.Prime ∧ 25 < p ∧ p < 25 + OMA.S_oeis_a090680.A033677 25 :=
  ⟨29, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 25 :=
      A033677_gt_sq (n := 25) (g := 4) (by norm_num)
    omega⟩

lemma tbl_26 : ∃ p : ℕ, p.Prime ∧ 26 < p ∧ p < 26 + OMA.S_oeis_a090680.A033677 26 :=
  ⟨29, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 26 :=
      A033677_gt_sq (n := 26) (g := 3) (by norm_num)
    omega⟩

lemma tbl_27 : ∃ p : ℕ, p.Prime ∧ 27 < p ∧ p < 27 + OMA.S_oeis_a090680.A033677 27 :=
  ⟨29, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 27 :=
      A033677_gt_sq (n := 27) (g := 2) (by norm_num)
    omega⟩

lemma tbl_28 : ∃ p : ℕ, p.Prime ∧ 28 < p ∧ p < 28 + OMA.S_oeis_a090680.A033677 28 :=
  ⟨29, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 28 :=
      A033677_gt_sq (n := 28) (g := 1) (by norm_num)
    omega⟩

lemma tbl_29 : ∃ p : ℕ, p.Prime ∧ 29 < p ∧ p < 29 + OMA.S_oeis_a090680.A033677 29 :=
  ⟨31, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 29 :=
      A033677_gt_sq (n := 29) (g := 2) (by norm_num)
    omega⟩

lemma tbl_30 : ∃ p : ℕ, p.Prime ∧ 30 < p ∧ p < 30 + OMA.S_oeis_a090680.A033677 30 :=
  ⟨31, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 30 :=
      A033677_gt_sq (n := 30) (g := 1) (by norm_num)
    omega⟩

lemma tbl_31 : ∃ p : ℕ, p.Prime ∧ 31 < p ∧ p < 31 + OMA.S_oeis_a090680.A033677 31 :=
  ⟨37, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 31 :=
      A033677_gt_fin (n := 31) (g := 6) (by decide)
    omega⟩

lemma tbl_32 : ∃ p : ℕ, p.Prime ∧ 32 < p ∧ p < 32 + OMA.S_oeis_a090680.A033677 32 :=
  ⟨37, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 32 :=
      A033677_gt_sq (n := 32) (g := 5) (by norm_num)
    omega⟩

lemma tbl_33 : ∃ p : ℕ, p.Prime ∧ 33 < p ∧ p < 33 + OMA.S_oeis_a090680.A033677 33 :=
  ⟨37, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 33 :=
      A033677_gt_sq (n := 33) (g := 4) (by norm_num)
    omega⟩

lemma tbl_34 : ∃ p : ℕ, p.Prime ∧ 34 < p ∧ p < 34 + OMA.S_oeis_a090680.A033677 34 :=
  ⟨37, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 34 :=
      A033677_gt_sq (n := 34) (g := 3) (by norm_num)
    omega⟩

lemma tbl_35 : ∃ p : ℕ, p.Prime ∧ 35 < p ∧ p < 35 + OMA.S_oeis_a090680.A033677 35 :=
  ⟨37, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 35 :=
      A033677_gt_sq (n := 35) (g := 2) (by norm_num)
    omega⟩

lemma tbl_36 : ∃ p : ℕ, p.Prime ∧ 36 < p ∧ p < 36 + OMA.S_oeis_a090680.A033677 36 :=
  ⟨37, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 36 :=
      A033677_gt_sq (n := 36) (g := 1) (by norm_num)
    omega⟩

lemma tbl_37 : ∃ p : ℕ, p.Prime ∧ 37 < p ∧ p < 37 + OMA.S_oeis_a090680.A033677 37 :=
  ⟨41, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 37 :=
      A033677_gt_sq (n := 37) (g := 4) (by norm_num)
    omega⟩

lemma tbl_38 : ∃ p : ℕ, p.Prime ∧ 38 < p ∧ p < 38 + OMA.S_oeis_a090680.A033677 38 :=
  ⟨41, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 38 :=
      A033677_gt_sq (n := 38) (g := 3) (by norm_num)
    omega⟩

lemma tbl_39 : ∃ p : ℕ, p.Prime ∧ 39 < p ∧ p < 39 + OMA.S_oeis_a090680.A033677 39 :=
  ⟨41, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 39 :=
      A033677_gt_sq (n := 39) (g := 2) (by norm_num)
    omega⟩

lemma tbl_40 : ∃ p : ℕ, p.Prime ∧ 40 < p ∧ p < 40 + OMA.S_oeis_a090680.A033677 40 :=
  ⟨41, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 40 :=
      A033677_gt_sq (n := 40) (g := 1) (by norm_num)
    omega⟩

lemma tbl_41 : ∃ p : ℕ, p.Prime ∧ 41 < p ∧ p < 41 + OMA.S_oeis_a090680.A033677 41 :=
  ⟨43, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 41 :=
      A033677_gt_sq (n := 41) (g := 2) (by norm_num)
    omega⟩

lemma tbl_42 : ∃ p : ℕ, p.Prime ∧ 42 < p ∧ p < 42 + OMA.S_oeis_a090680.A033677 42 :=
  ⟨43, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 42 :=
      A033677_gt_sq (n := 42) (g := 1) (by norm_num)
    omega⟩

lemma tbl_43 : ∃ p : ℕ, p.Prime ∧ 43 < p ∧ p < 43 + OMA.S_oeis_a090680.A033677 43 :=
  ⟨47, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 43 :=
      A033677_gt_sq (n := 43) (g := 4) (by norm_num)
    omega⟩

lemma tbl_44 : ∃ p : ℕ, p.Prime ∧ 44 < p ∧ p < 44 + OMA.S_oeis_a090680.A033677 44 :=
  ⟨47, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 44 :=
      A033677_gt_sq (n := 44) (g := 3) (by norm_num)
    omega⟩

lemma tbl_45 : ∃ p : ℕ, p.Prime ∧ 45 < p ∧ p < 45 + OMA.S_oeis_a090680.A033677 45 :=
  ⟨47, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 45 :=
      A033677_gt_sq (n := 45) (g := 2) (by norm_num)
    omega⟩

lemma tbl_46 : ∃ p : ℕ, p.Prime ∧ 46 < p ∧ p < 46 + OMA.S_oeis_a090680.A033677 46 :=
  ⟨47, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 46 :=
      A033677_gt_sq (n := 46) (g := 1) (by norm_num)
    omega⟩

lemma tbl_47 : ∃ p : ℕ, p.Prime ∧ 47 < p ∧ p < 47 + OMA.S_oeis_a090680.A033677 47 :=
  ⟨53, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 47 :=
      A033677_gt_sq (n := 47) (g := 6) (by norm_num)
    omega⟩

lemma tbl_48 : ∃ p : ℕ, p.Prime ∧ 48 < p ∧ p < 48 + OMA.S_oeis_a090680.A033677 48 :=
  ⟨53, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 48 :=
      A033677_gt_sq (n := 48) (g := 5) (by norm_num)
    omega⟩

lemma tbl_49 : ∃ p : ℕ, p.Prime ∧ 49 < p ∧ p < 49 + OMA.S_oeis_a090680.A033677 49 :=
  ⟨53, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 49 :=
      A033677_gt_sq (n := 49) (g := 4) (by norm_num)
    omega⟩

lemma tbl_50 : ∃ p : ℕ, p.Prime ∧ 50 < p ∧ p < 50 + OMA.S_oeis_a090680.A033677 50 :=
  ⟨53, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 50 :=
      A033677_gt_sq (n := 50) (g := 3) (by norm_num)
    omega⟩

lemma tbl_51 : ∃ p : ℕ, p.Prime ∧ 51 < p ∧ p < 51 + OMA.S_oeis_a090680.A033677 51 :=
  ⟨53, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 51 :=
      A033677_gt_sq (n := 51) (g := 2) (by norm_num)
    omega⟩

lemma tbl_52 : ∃ p : ℕ, p.Prime ∧ 52 < p ∧ p < 52 + OMA.S_oeis_a090680.A033677 52 :=
  ⟨53, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 52 :=
      A033677_gt_sq (n := 52) (g := 1) (by norm_num)
    omega⟩

lemma tbl_53 : ∃ p : ℕ, p.Prime ∧ 53 < p ∧ p < 53 + OMA.S_oeis_a090680.A033677 53 :=
  ⟨59, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 53 :=
      A033677_gt_sq (n := 53) (g := 6) (by norm_num)
    omega⟩

lemma tbl_54 : ∃ p : ℕ, p.Prime ∧ 54 < p ∧ p < 54 + OMA.S_oeis_a090680.A033677 54 :=
  ⟨59, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 54 :=
      A033677_gt_sq (n := 54) (g := 5) (by norm_num)
    omega⟩

lemma tbl_55 : ∃ p : ℕ, p.Prime ∧ 55 < p ∧ p < 55 + OMA.S_oeis_a090680.A033677 55 :=
  ⟨59, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 55 :=
      A033677_gt_sq (n := 55) (g := 4) (by norm_num)
    omega⟩

lemma tbl_56 : ∃ p : ℕ, p.Prime ∧ 56 < p ∧ p < 56 + OMA.S_oeis_a090680.A033677 56 :=
  ⟨59, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 56 :=
      A033677_gt_sq (n := 56) (g := 3) (by norm_num)
    omega⟩

lemma tbl_57 : ∃ p : ℕ, p.Prime ∧ 57 < p ∧ p < 57 + OMA.S_oeis_a090680.A033677 57 :=
  ⟨59, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 57 :=
      A033677_gt_sq (n := 57) (g := 2) (by norm_num)
    omega⟩

lemma tbl_58 : ∃ p : ℕ, p.Prime ∧ 58 < p ∧ p < 58 + OMA.S_oeis_a090680.A033677 58 :=
  ⟨59, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 58 :=
      A033677_gt_sq (n := 58) (g := 1) (by norm_num)
    omega⟩

lemma tbl_59 : ∃ p : ℕ, p.Prime ∧ 59 < p ∧ p < 59 + OMA.S_oeis_a090680.A033677 59 :=
  ⟨61, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 59 :=
      A033677_gt_sq (n := 59) (g := 2) (by norm_num)
    omega⟩

lemma tbl_60 : ∃ p : ℕ, p.Prime ∧ 60 < p ∧ p < 60 + OMA.S_oeis_a090680.A033677 60 :=
  ⟨61, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 60 :=
      A033677_gt_sq (n := 60) (g := 1) (by norm_num)
    omega⟩

lemma tbl_61 : ∃ p : ℕ, p.Prime ∧ 61 < p ∧ p < 61 + OMA.S_oeis_a090680.A033677 61 :=
  ⟨67, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 61 :=
      A033677_gt_sq (n := 61) (g := 6) (by norm_num)
    omega⟩

lemma tbl_62 : ∃ p : ℕ, p.Prime ∧ 62 < p ∧ p < 62 + OMA.S_oeis_a090680.A033677 62 :=
  ⟨67, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 62 :=
      A033677_gt_sq (n := 62) (g := 5) (by norm_num)
    omega⟩

lemma tbl_63 : ∃ p : ℕ, p.Prime ∧ 63 < p ∧ p < 63 + OMA.S_oeis_a090680.A033677 63 :=
  ⟨67, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 63 :=
      A033677_gt_sq (n := 63) (g := 4) (by norm_num)
    omega⟩

lemma tbl_64 : ∃ p : ℕ, p.Prime ∧ 64 < p ∧ p < 64 + OMA.S_oeis_a090680.A033677 64 :=
  ⟨67, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 64 :=
      A033677_gt_sq (n := 64) (g := 3) (by norm_num)
    omega⟩

lemma tbl_65 : ∃ p : ℕ, p.Prime ∧ 65 < p ∧ p < 65 + OMA.S_oeis_a090680.A033677 65 :=
  ⟨67, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 65 :=
      A033677_gt_sq (n := 65) (g := 2) (by norm_num)
    omega⟩

lemma tbl_66 : ∃ p : ℕ, p.Prime ∧ 66 < p ∧ p < 66 + OMA.S_oeis_a090680.A033677 66 :=
  ⟨67, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 66 :=
      A033677_gt_sq (n := 66) (g := 1) (by norm_num)
    omega⟩

lemma tbl_67 : ∃ p : ℕ, p.Prime ∧ 67 < p ∧ p < 67 + OMA.S_oeis_a090680.A033677 67 :=
  ⟨71, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 67 :=
      A033677_gt_sq (n := 67) (g := 4) (by norm_num)
    omega⟩

lemma tbl_68 : ∃ p : ℕ, p.Prime ∧ 68 < p ∧ p < 68 + OMA.S_oeis_a090680.A033677 68 :=
  ⟨71, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 68 :=
      A033677_gt_sq (n := 68) (g := 3) (by norm_num)
    omega⟩

lemma tbl_69 : ∃ p : ℕ, p.Prime ∧ 69 < p ∧ p < 69 + OMA.S_oeis_a090680.A033677 69 :=
  ⟨71, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 69 :=
      A033677_gt_sq (n := 69) (g := 2) (by norm_num)
    omega⟩

lemma tbl_70 : ∃ p : ℕ, p.Prime ∧ 70 < p ∧ p < 70 + OMA.S_oeis_a090680.A033677 70 :=
  ⟨71, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 70 :=
      A033677_gt_sq (n := 70) (g := 1) (by norm_num)
    omega⟩

lemma tbl_71 : ∃ p : ℕ, p.Prime ∧ 71 < p ∧ p < 71 + OMA.S_oeis_a090680.A033677 71 :=
  ⟨73, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 71 :=
      A033677_gt_sq (n := 71) (g := 2) (by norm_num)
    omega⟩

lemma tbl_72 : ∃ p : ℕ, p.Prime ∧ 72 < p ∧ p < 72 + OMA.S_oeis_a090680.A033677 72 :=
  ⟨73, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 72 :=
      A033677_gt_sq (n := 72) (g := 1) (by norm_num)
    omega⟩

lemma tbl_73 : ∃ p : ℕ, p.Prime ∧ 73 < p ∧ p < 73 + OMA.S_oeis_a090680.A033677 73 :=
  ⟨79, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 73 :=
      A033677_gt_sq (n := 73) (g := 6) (by norm_num)
    omega⟩

lemma tbl_74 : ∃ p : ℕ, p.Prime ∧ 74 < p ∧ p < 74 + OMA.S_oeis_a090680.A033677 74 :=
  ⟨79, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 74 :=
      A033677_gt_sq (n := 74) (g := 5) (by norm_num)
    omega⟩

lemma tbl_75 : ∃ p : ℕ, p.Prime ∧ 75 < p ∧ p < 75 + OMA.S_oeis_a090680.A033677 75 :=
  ⟨79, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 75 :=
      A033677_gt_sq (n := 75) (g := 4) (by norm_num)
    omega⟩

lemma tbl_76 : ∃ p : ℕ, p.Prime ∧ 76 < p ∧ p < 76 + OMA.S_oeis_a090680.A033677 76 :=
  ⟨79, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 76 :=
      A033677_gt_sq (n := 76) (g := 3) (by norm_num)
    omega⟩

lemma tbl_77 : ∃ p : ℕ, p.Prime ∧ 77 < p ∧ p < 77 + OMA.S_oeis_a090680.A033677 77 :=
  ⟨79, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 77 :=
      A033677_gt_sq (n := 77) (g := 2) (by norm_num)
    omega⟩

lemma tbl_78 : ∃ p : ℕ, p.Prime ∧ 78 < p ∧ p < 78 + OMA.S_oeis_a090680.A033677 78 :=
  ⟨79, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 78 :=
      A033677_gt_sq (n := 78) (g := 1) (by norm_num)
    omega⟩

lemma tbl_79 : ∃ p : ℕ, p.Prime ∧ 79 < p ∧ p < 79 + OMA.S_oeis_a090680.A033677 79 :=
  ⟨83, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 79 :=
      A033677_gt_sq (n := 79) (g := 4) (by norm_num)
    omega⟩

lemma tbl_80 : ∃ p : ℕ, p.Prime ∧ 80 < p ∧ p < 80 + OMA.S_oeis_a090680.A033677 80 :=
  ⟨83, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 80 :=
      A033677_gt_sq (n := 80) (g := 3) (by norm_num)
    omega⟩

lemma tbl_81 : ∃ p : ℕ, p.Prime ∧ 81 < p ∧ p < 81 + OMA.S_oeis_a090680.A033677 81 :=
  ⟨83, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 81 :=
      A033677_gt_sq (n := 81) (g := 2) (by norm_num)
    omega⟩

lemma tbl_82 : ∃ p : ℕ, p.Prime ∧ 82 < p ∧ p < 82 + OMA.S_oeis_a090680.A033677 82 :=
  ⟨83, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 82 :=
      A033677_gt_sq (n := 82) (g := 1) (by norm_num)
    omega⟩

lemma tbl_83 : ∃ p : ℕ, p.Prime ∧ 83 < p ∧ p < 83 + OMA.S_oeis_a090680.A033677 83 :=
  ⟨89, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 83 :=
      A033677_gt_sq (n := 83) (g := 6) (by norm_num)
    omega⟩

lemma tbl_84 : ∃ p : ℕ, p.Prime ∧ 84 < p ∧ p < 84 + OMA.S_oeis_a090680.A033677 84 :=
  ⟨89, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 84 :=
      A033677_gt_sq (n := 84) (g := 5) (by norm_num)
    omega⟩

lemma tbl_85 : ∃ p : ℕ, p.Prime ∧ 85 < p ∧ p < 85 + OMA.S_oeis_a090680.A033677 85 :=
  ⟨89, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 85 :=
      A033677_gt_sq (n := 85) (g := 4) (by norm_num)
    omega⟩

lemma tbl_86 : ∃ p : ℕ, p.Prime ∧ 86 < p ∧ p < 86 + OMA.S_oeis_a090680.A033677 86 :=
  ⟨89, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 86 :=
      A033677_gt_sq (n := 86) (g := 3) (by norm_num)
    omega⟩

lemma tbl_87 : ∃ p : ℕ, p.Prime ∧ 87 < p ∧ p < 87 + OMA.S_oeis_a090680.A033677 87 :=
  ⟨89, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 87 :=
      A033677_gt_sq (n := 87) (g := 2) (by norm_num)
    omega⟩

lemma tbl_88 : ∃ p : ℕ, p.Prime ∧ 88 < p ∧ p < 88 + OMA.S_oeis_a090680.A033677 88 :=
  ⟨89, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 88 :=
      A033677_gt_sq (n := 88) (g := 1) (by norm_num)
    omega⟩

lemma tbl_89 : ∃ p : ℕ, p.Prime ∧ 89 < p ∧ p < 89 + OMA.S_oeis_a090680.A033677 89 :=
  ⟨97, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 89 :=
      A033677_gt_sq (n := 89) (g := 8) (by norm_num)
    omega⟩

lemma tbl_90 : ∃ p : ℕ, p.Prime ∧ 90 < p ∧ p < 90 + OMA.S_oeis_a090680.A033677 90 :=
  ⟨97, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 90 :=
      A033677_gt_sq (n := 90) (g := 7) (by norm_num)
    omega⟩

lemma tbl_91 : ∃ p : ℕ, p.Prime ∧ 91 < p ∧ p < 91 + OMA.S_oeis_a090680.A033677 91 :=
  ⟨97, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 91 :=
      A033677_gt_sq (n := 91) (g := 6) (by norm_num)
    omega⟩

lemma tbl_92 : ∃ p : ℕ, p.Prime ∧ 92 < p ∧ p < 92 + OMA.S_oeis_a090680.A033677 92 :=
  ⟨97, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 92 :=
      A033677_gt_sq (n := 92) (g := 5) (by norm_num)
    omega⟩

lemma tbl_93 : ∃ p : ℕ, p.Prime ∧ 93 < p ∧ p < 93 + OMA.S_oeis_a090680.A033677 93 :=
  ⟨97, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 93 :=
      A033677_gt_sq (n := 93) (g := 4) (by norm_num)
    omega⟩

lemma tbl_94 : ∃ p : ℕ, p.Prime ∧ 94 < p ∧ p < 94 + OMA.S_oeis_a090680.A033677 94 :=
  ⟨97, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 94 :=
      A033677_gt_sq (n := 94) (g := 3) (by norm_num)
    omega⟩

lemma tbl_95 : ∃ p : ℕ, p.Prime ∧ 95 < p ∧ p < 95 + OMA.S_oeis_a090680.A033677 95 :=
  ⟨97, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 95 :=
      A033677_gt_sq (n := 95) (g := 2) (by norm_num)
    omega⟩

lemma tbl_96 : ∃ p : ℕ, p.Prime ∧ 96 < p ∧ p < 96 + OMA.S_oeis_a090680.A033677 96 :=
  ⟨97, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 96 :=
      A033677_gt_sq (n := 96) (g := 1) (by norm_num)
    omega⟩

lemma tbl_97 : ∃ p : ℕ, p.Prime ∧ 97 < p ∧ p < 97 + OMA.S_oeis_a090680.A033677 97 :=
  ⟨101, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 97 :=
      A033677_gt_sq (n := 97) (g := 4) (by norm_num)
    omega⟩

lemma tbl_98 : ∃ p : ℕ, p.Prime ∧ 98 < p ∧ p < 98 + OMA.S_oeis_a090680.A033677 98 :=
  ⟨101, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 98 :=
      A033677_gt_sq (n := 98) (g := 3) (by norm_num)
    omega⟩

lemma tbl_99 : ∃ p : ℕ, p.Prime ∧ 99 < p ∧ p < 99 + OMA.S_oeis_a090680.A033677 99 :=
  ⟨101, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 99 :=
      A033677_gt_sq (n := 99) (g := 2) (by norm_num)
    omega⟩

lemma tbl_100 : ∃ p : ℕ, p.Prime ∧ 100 < p ∧ p < 100 + OMA.S_oeis_a090680.A033677 100 :=
  ⟨101, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 100 :=
      A033677_gt_sq (n := 100) (g := 1) (by norm_num)
    omega⟩

lemma tbl_101 : ∃ p : ℕ, p.Prime ∧ 101 < p ∧ p < 101 + OMA.S_oeis_a090680.A033677 101 :=
  ⟨103, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 101 :=
      A033677_gt_sq (n := 101) (g := 2) (by norm_num)
    omega⟩

lemma tbl_102 : ∃ p : ℕ, p.Prime ∧ 102 < p ∧ p < 102 + OMA.S_oeis_a090680.A033677 102 :=
  ⟨103, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 102 :=
      A033677_gt_sq (n := 102) (g := 1) (by norm_num)
    omega⟩

lemma tbl_103 : ∃ p : ℕ, p.Prime ∧ 103 < p ∧ p < 103 + OMA.S_oeis_a090680.A033677 103 :=
  ⟨107, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 103 :=
      A033677_gt_sq (n := 103) (g := 4) (by norm_num)
    omega⟩

lemma tbl_104 : ∃ p : ℕ, p.Prime ∧ 104 < p ∧ p < 104 + OMA.S_oeis_a090680.A033677 104 :=
  ⟨107, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 104 :=
      A033677_gt_sq (n := 104) (g := 3) (by norm_num)
    omega⟩

lemma tbl_105 : ∃ p : ℕ, p.Prime ∧ 105 < p ∧ p < 105 + OMA.S_oeis_a090680.A033677 105 :=
  ⟨107, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 105 :=
      A033677_gt_sq (n := 105) (g := 2) (by norm_num)
    omega⟩

lemma tbl_106 : ∃ p : ℕ, p.Prime ∧ 106 < p ∧ p < 106 + OMA.S_oeis_a090680.A033677 106 :=
  ⟨107, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 106 :=
      A033677_gt_sq (n := 106) (g := 1) (by norm_num)
    omega⟩

lemma tbl_107 : ∃ p : ℕ, p.Prime ∧ 107 < p ∧ p < 107 + OMA.S_oeis_a090680.A033677 107 :=
  ⟨109, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 107 :=
      A033677_gt_sq (n := 107) (g := 2) (by norm_num)
    omega⟩

lemma tbl_108 : ∃ p : ℕ, p.Prime ∧ 108 < p ∧ p < 108 + OMA.S_oeis_a090680.A033677 108 :=
  ⟨109, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 108 :=
      A033677_gt_sq (n := 108) (g := 1) (by norm_num)
    omega⟩

lemma tbl_109 : ∃ p : ℕ, p.Prime ∧ 109 < p ∧ p < 109 + OMA.S_oeis_a090680.A033677 109 :=
  ⟨113, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 109 :=
      A033677_gt_sq (n := 109) (g := 4) (by norm_num)
    omega⟩

lemma tbl_110 : ∃ p : ℕ, p.Prime ∧ 110 < p ∧ p < 110 + OMA.S_oeis_a090680.A033677 110 :=
  ⟨113, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 110 :=
      A033677_gt_sq (n := 110) (g := 3) (by norm_num)
    omega⟩

lemma tbl_111 : ∃ p : ℕ, p.Prime ∧ 111 < p ∧ p < 111 + OMA.S_oeis_a090680.A033677 111 :=
  ⟨113, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 111 :=
      A033677_gt_sq (n := 111) (g := 2) (by norm_num)
    omega⟩

lemma tbl_112 : ∃ p : ℕ, p.Prime ∧ 112 < p ∧ p < 112 + OMA.S_oeis_a090680.A033677 112 :=
  ⟨113, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 112 :=
      A033677_gt_sq (n := 112) (g := 1) (by norm_num)
    omega⟩

lemma tbl_113 : ∃ p : ℕ, p.Prime ∧ 113 < p ∧ p < 113 + OMA.S_oeis_a090680.A033677 113 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 14 < OMA.S_oeis_a090680.A033677 113 :=
      A033677_gt_fin (n := 113) (g := 14) (by decide)
    omega⟩

lemma tbl_114 : ∃ p : ℕ, p.Prime ∧ 114 < p ∧ p < 114 + OMA.S_oeis_a090680.A033677 114 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 13 < OMA.S_oeis_a090680.A033677 114 :=
      A033677_gt_fin (n := 114) (g := 13) (by decide)
    omega⟩

lemma tbl_115 : ∃ p : ℕ, p.Prime ∧ 115 < p ∧ p < 115 + OMA.S_oeis_a090680.A033677 115 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 115 :=
      A033677_gt_fin (n := 115) (g := 12) (by decide)
    omega⟩

lemma tbl_116 : ∃ p : ℕ, p.Prime ∧ 116 < p ∧ p < 116 + OMA.S_oeis_a090680.A033677 116 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 116 :=
      A033677_gt_fin (n := 116) (g := 11) (by decide)
    omega⟩

lemma tbl_117 : ∃ p : ℕ, p.Prime ∧ 117 < p ∧ p < 117 + OMA.S_oeis_a090680.A033677 117 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 117 :=
      A033677_gt_sq (n := 117) (g := 10) (by norm_num)
    omega⟩

lemma tbl_118 : ∃ p : ℕ, p.Prime ∧ 118 < p ∧ p < 118 + OMA.S_oeis_a090680.A033677 118 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 118 :=
      A033677_gt_sq (n := 118) (g := 9) (by norm_num)
    omega⟩

lemma tbl_119 : ∃ p : ℕ, p.Prime ∧ 119 < p ∧ p < 119 + OMA.S_oeis_a090680.A033677 119 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 119 :=
      A033677_gt_sq (n := 119) (g := 8) (by norm_num)
    omega⟩

lemma tbl_120 : ∃ p : ℕ, p.Prime ∧ 120 < p ∧ p < 120 + OMA.S_oeis_a090680.A033677 120 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 120 :=
      A033677_gt_sq (n := 120) (g := 7) (by norm_num)
    omega⟩

lemma tbl_121 : ∃ p : ℕ, p.Prime ∧ 121 < p ∧ p < 121 + OMA.S_oeis_a090680.A033677 121 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 121 :=
      A033677_gt_sq (n := 121) (g := 6) (by norm_num)
    omega⟩

lemma tbl_122 : ∃ p : ℕ, p.Prime ∧ 122 < p ∧ p < 122 + OMA.S_oeis_a090680.A033677 122 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 122 :=
      A033677_gt_sq (n := 122) (g := 5) (by norm_num)
    omega⟩

lemma tbl_123 : ∃ p : ℕ, p.Prime ∧ 123 < p ∧ p < 123 + OMA.S_oeis_a090680.A033677 123 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 123 :=
      A033677_gt_sq (n := 123) (g := 4) (by norm_num)
    omega⟩

lemma tbl_124 : ∃ p : ℕ, p.Prime ∧ 124 < p ∧ p < 124 + OMA.S_oeis_a090680.A033677 124 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 124 :=
      A033677_gt_sq (n := 124) (g := 3) (by norm_num)
    omega⟩

lemma tbl_125 : ∃ p : ℕ, p.Prime ∧ 125 < p ∧ p < 125 + OMA.S_oeis_a090680.A033677 125 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 125 :=
      A033677_gt_sq (n := 125) (g := 2) (by norm_num)
    omega⟩

lemma tbl_126 : ∃ p : ℕ, p.Prime ∧ 126 < p ∧ p < 126 + OMA.S_oeis_a090680.A033677 126 :=
  ⟨127, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 126 :=
      A033677_gt_sq (n := 126) (g := 1) (by norm_num)
    omega⟩

lemma tbl_127 : ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p < 127 + OMA.S_oeis_a090680.A033677 127 :=
  ⟨131, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 127 :=
      A033677_gt_sq (n := 127) (g := 4) (by norm_num)
    omega⟩

lemma tbl_128 : ∃ p : ℕ, p.Prime ∧ 128 < p ∧ p < 128 + OMA.S_oeis_a090680.A033677 128 :=
  ⟨131, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 128 :=
      A033677_gt_sq (n := 128) (g := 3) (by norm_num)
    omega⟩

lemma tbl_129 : ∃ p : ℕ, p.Prime ∧ 129 < p ∧ p < 129 + OMA.S_oeis_a090680.A033677 129 :=
  ⟨131, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 129 :=
      A033677_gt_sq (n := 129) (g := 2) (by norm_num)
    omega⟩

lemma tbl_130 : ∃ p : ℕ, p.Prime ∧ 130 < p ∧ p < 130 + OMA.S_oeis_a090680.A033677 130 :=
  ⟨131, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 130 :=
      A033677_gt_sq (n := 130) (g := 1) (by norm_num)
    omega⟩

lemma tbl_131 : ∃ p : ℕ, p.Prime ∧ 131 < p ∧ p < 131 + OMA.S_oeis_a090680.A033677 131 :=
  ⟨137, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 131 :=
      A033677_gt_sq (n := 131) (g := 6) (by norm_num)
    omega⟩

lemma tbl_132 : ∃ p : ℕ, p.Prime ∧ 132 < p ∧ p < 132 + OMA.S_oeis_a090680.A033677 132 :=
  ⟨137, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 132 :=
      A033677_gt_sq (n := 132) (g := 5) (by norm_num)
    omega⟩

lemma tbl_133 : ∃ p : ℕ, p.Prime ∧ 133 < p ∧ p < 133 + OMA.S_oeis_a090680.A033677 133 :=
  ⟨137, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 133 :=
      A033677_gt_sq (n := 133) (g := 4) (by norm_num)
    omega⟩

lemma tbl_134 : ∃ p : ℕ, p.Prime ∧ 134 < p ∧ p < 134 + OMA.S_oeis_a090680.A033677 134 :=
  ⟨137, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 134 :=
      A033677_gt_sq (n := 134) (g := 3) (by norm_num)
    omega⟩

lemma tbl_135 : ∃ p : ℕ, p.Prime ∧ 135 < p ∧ p < 135 + OMA.S_oeis_a090680.A033677 135 :=
  ⟨137, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 135 :=
      A033677_gt_sq (n := 135) (g := 2) (by norm_num)
    omega⟩

lemma tbl_136 : ∃ p : ℕ, p.Prime ∧ 136 < p ∧ p < 136 + OMA.S_oeis_a090680.A033677 136 :=
  ⟨137, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 136 :=
      A033677_gt_sq (n := 136) (g := 1) (by norm_num)
    omega⟩

lemma tbl_137 : ∃ p : ℕ, p.Prime ∧ 137 < p ∧ p < 137 + OMA.S_oeis_a090680.A033677 137 :=
  ⟨139, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 137 :=
      A033677_gt_sq (n := 137) (g := 2) (by norm_num)
    omega⟩

lemma tbl_138 : ∃ p : ℕ, p.Prime ∧ 138 < p ∧ p < 138 + OMA.S_oeis_a090680.A033677 138 :=
  ⟨139, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 138 :=
      A033677_gt_sq (n := 138) (g := 1) (by norm_num)
    omega⟩

lemma tbl_139 : ∃ p : ℕ, p.Prime ∧ 139 < p ∧ p < 139 + OMA.S_oeis_a090680.A033677 139 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 139 :=
      A033677_gt_sq (n := 139) (g := 10) (by norm_num)
    omega⟩

lemma tbl_140 : ∃ p : ℕ, p.Prime ∧ 140 < p ∧ p < 140 + OMA.S_oeis_a090680.A033677 140 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 140 :=
      A033677_gt_sq (n := 140) (g := 9) (by norm_num)
    omega⟩

lemma tbl_141 : ∃ p : ℕ, p.Prime ∧ 141 < p ∧ p < 141 + OMA.S_oeis_a090680.A033677 141 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 141 :=
      A033677_gt_sq (n := 141) (g := 8) (by norm_num)
    omega⟩

lemma tbl_142 : ∃ p : ℕ, p.Prime ∧ 142 < p ∧ p < 142 + OMA.S_oeis_a090680.A033677 142 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 142 :=
      A033677_gt_sq (n := 142) (g := 7) (by norm_num)
    omega⟩

lemma tbl_143 : ∃ p : ℕ, p.Prime ∧ 143 < p ∧ p < 143 + OMA.S_oeis_a090680.A033677 143 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 143 :=
      A033677_gt_sq (n := 143) (g := 6) (by norm_num)
    omega⟩

lemma tbl_144 : ∃ p : ℕ, p.Prime ∧ 144 < p ∧ p < 144 + OMA.S_oeis_a090680.A033677 144 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 144 :=
      A033677_gt_sq (n := 144) (g := 5) (by norm_num)
    omega⟩

lemma tbl_145 : ∃ p : ℕ, p.Prime ∧ 145 < p ∧ p < 145 + OMA.S_oeis_a090680.A033677 145 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 145 :=
      A033677_gt_sq (n := 145) (g := 4) (by norm_num)
    omega⟩

lemma tbl_146 : ∃ p : ℕ, p.Prime ∧ 146 < p ∧ p < 146 + OMA.S_oeis_a090680.A033677 146 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 146 :=
      A033677_gt_sq (n := 146) (g := 3) (by norm_num)
    omega⟩

lemma tbl_147 : ∃ p : ℕ, p.Prime ∧ 147 < p ∧ p < 147 + OMA.S_oeis_a090680.A033677 147 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 147 :=
      A033677_gt_sq (n := 147) (g := 2) (by norm_num)
    omega⟩

lemma tbl_148 : ∃ p : ℕ, p.Prime ∧ 148 < p ∧ p < 148 + OMA.S_oeis_a090680.A033677 148 :=
  ⟨149, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 148 :=
      A033677_gt_sq (n := 148) (g := 1) (by norm_num)
    omega⟩

lemma tbl_149 : ∃ p : ℕ, p.Prime ∧ 149 < p ∧ p < 149 + OMA.S_oeis_a090680.A033677 149 :=
  ⟨151, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 149 :=
      A033677_gt_sq (n := 149) (g := 2) (by norm_num)
    omega⟩

lemma tbl_150 : ∃ p : ℕ, p.Prime ∧ 150 < p ∧ p < 150 + OMA.S_oeis_a090680.A033677 150 :=
  ⟨151, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 150 :=
      A033677_gt_sq (n := 150) (g := 1) (by norm_num)
    omega⟩

lemma tbl_151 : ∃ p : ℕ, p.Prime ∧ 151 < p ∧ p < 151 + OMA.S_oeis_a090680.A033677 151 :=
  ⟨157, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 151 :=
      A033677_gt_sq (n := 151) (g := 6) (by norm_num)
    omega⟩

lemma tbl_152 : ∃ p : ℕ, p.Prime ∧ 152 < p ∧ p < 152 + OMA.S_oeis_a090680.A033677 152 :=
  ⟨157, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 152 :=
      A033677_gt_sq (n := 152) (g := 5) (by norm_num)
    omega⟩

lemma tbl_153 : ∃ p : ℕ, p.Prime ∧ 153 < p ∧ p < 153 + OMA.S_oeis_a090680.A033677 153 :=
  ⟨157, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 153 :=
      A033677_gt_sq (n := 153) (g := 4) (by norm_num)
    omega⟩

lemma tbl_154 : ∃ p : ℕ, p.Prime ∧ 154 < p ∧ p < 154 + OMA.S_oeis_a090680.A033677 154 :=
  ⟨157, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 154 :=
      A033677_gt_sq (n := 154) (g := 3) (by norm_num)
    omega⟩

lemma tbl_155 : ∃ p : ℕ, p.Prime ∧ 155 < p ∧ p < 155 + OMA.S_oeis_a090680.A033677 155 :=
  ⟨157, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 155 :=
      A033677_gt_sq (n := 155) (g := 2) (by norm_num)
    omega⟩

lemma tbl_156 : ∃ p : ℕ, p.Prime ∧ 156 < p ∧ p < 156 + OMA.S_oeis_a090680.A033677 156 :=
  ⟨157, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 156 :=
      A033677_gt_sq (n := 156) (g := 1) (by norm_num)
    omega⟩

lemma tbl_157 : ∃ p : ℕ, p.Prime ∧ 157 < p ∧ p < 157 + OMA.S_oeis_a090680.A033677 157 :=
  ⟨163, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 157 :=
      A033677_gt_sq (n := 157) (g := 6) (by norm_num)
    omega⟩

lemma tbl_158 : ∃ p : ℕ, p.Prime ∧ 158 < p ∧ p < 158 + OMA.S_oeis_a090680.A033677 158 :=
  ⟨163, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 158 :=
      A033677_gt_sq (n := 158) (g := 5) (by norm_num)
    omega⟩

lemma tbl_159 : ∃ p : ℕ, p.Prime ∧ 159 < p ∧ p < 159 + OMA.S_oeis_a090680.A033677 159 :=
  ⟨163, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 159 :=
      A033677_gt_sq (n := 159) (g := 4) (by norm_num)
    omega⟩

lemma tbl_160 : ∃ p : ℕ, p.Prime ∧ 160 < p ∧ p < 160 + OMA.S_oeis_a090680.A033677 160 :=
  ⟨163, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 160 :=
      A033677_gt_sq (n := 160) (g := 3) (by norm_num)
    omega⟩

lemma tbl_161 : ∃ p : ℕ, p.Prime ∧ 161 < p ∧ p < 161 + OMA.S_oeis_a090680.A033677 161 :=
  ⟨163, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 161 :=
      A033677_gt_sq (n := 161) (g := 2) (by norm_num)
    omega⟩

lemma tbl_162 : ∃ p : ℕ, p.Prime ∧ 162 < p ∧ p < 162 + OMA.S_oeis_a090680.A033677 162 :=
  ⟨163, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 162 :=
      A033677_gt_sq (n := 162) (g := 1) (by norm_num)
    omega⟩

lemma tbl_163 : ∃ p : ℕ, p.Prime ∧ 163 < p ∧ p < 163 + OMA.S_oeis_a090680.A033677 163 :=
  ⟨167, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 163 :=
      A033677_gt_sq (n := 163) (g := 4) (by norm_num)
    omega⟩

lemma tbl_164 : ∃ p : ℕ, p.Prime ∧ 164 < p ∧ p < 164 + OMA.S_oeis_a090680.A033677 164 :=
  ⟨167, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 164 :=
      A033677_gt_sq (n := 164) (g := 3) (by norm_num)
    omega⟩

lemma tbl_165 : ∃ p : ℕ, p.Prime ∧ 165 < p ∧ p < 165 + OMA.S_oeis_a090680.A033677 165 :=
  ⟨167, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 165 :=
      A033677_gt_sq (n := 165) (g := 2) (by norm_num)
    omega⟩

lemma tbl_166 : ∃ p : ℕ, p.Prime ∧ 166 < p ∧ p < 166 + OMA.S_oeis_a090680.A033677 166 :=
  ⟨167, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 166 :=
      A033677_gt_sq (n := 166) (g := 1) (by norm_num)
    omega⟩

lemma tbl_167 : ∃ p : ℕ, p.Prime ∧ 167 < p ∧ p < 167 + OMA.S_oeis_a090680.A033677 167 :=
  ⟨173, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 167 :=
      A033677_gt_sq (n := 167) (g := 6) (by norm_num)
    omega⟩

lemma tbl_168 : ∃ p : ℕ, p.Prime ∧ 168 < p ∧ p < 168 + OMA.S_oeis_a090680.A033677 168 :=
  ⟨173, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 168 :=
      A033677_gt_sq (n := 168) (g := 5) (by norm_num)
    omega⟩

lemma tbl_169 : ∃ p : ℕ, p.Prime ∧ 169 < p ∧ p < 169 + OMA.S_oeis_a090680.A033677 169 :=
  ⟨173, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 169 :=
      A033677_gt_sq (n := 169) (g := 4) (by norm_num)
    omega⟩

lemma tbl_170 : ∃ p : ℕ, p.Prime ∧ 170 < p ∧ p < 170 + OMA.S_oeis_a090680.A033677 170 :=
  ⟨173, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 170 :=
      A033677_gt_sq (n := 170) (g := 3) (by norm_num)
    omega⟩

lemma tbl_171 : ∃ p : ℕ, p.Prime ∧ 171 < p ∧ p < 171 + OMA.S_oeis_a090680.A033677 171 :=
  ⟨173, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 171 :=
      A033677_gt_sq (n := 171) (g := 2) (by norm_num)
    omega⟩

lemma tbl_172 : ∃ p : ℕ, p.Prime ∧ 172 < p ∧ p < 172 + OMA.S_oeis_a090680.A033677 172 :=
  ⟨173, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 172 :=
      A033677_gt_sq (n := 172) (g := 1) (by norm_num)
    omega⟩

lemma tbl_173 : ∃ p : ℕ, p.Prime ∧ 173 < p ∧ p < 173 + OMA.S_oeis_a090680.A033677 173 :=
  ⟨179, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 173 :=
      A033677_gt_sq (n := 173) (g := 6) (by norm_num)
    omega⟩

lemma tbl_174 : ∃ p : ℕ, p.Prime ∧ 174 < p ∧ p < 174 + OMA.S_oeis_a090680.A033677 174 :=
  ⟨179, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 174 :=
      A033677_gt_sq (n := 174) (g := 5) (by norm_num)
    omega⟩

lemma tbl_175 : ∃ p : ℕ, p.Prime ∧ 175 < p ∧ p < 175 + OMA.S_oeis_a090680.A033677 175 :=
  ⟨179, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 175 :=
      A033677_gt_sq (n := 175) (g := 4) (by norm_num)
    omega⟩

lemma tbl_176 : ∃ p : ℕ, p.Prime ∧ 176 < p ∧ p < 176 + OMA.S_oeis_a090680.A033677 176 :=
  ⟨179, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 176 :=
      A033677_gt_sq (n := 176) (g := 3) (by norm_num)
    omega⟩

lemma tbl_177 : ∃ p : ℕ, p.Prime ∧ 177 < p ∧ p < 177 + OMA.S_oeis_a090680.A033677 177 :=
  ⟨179, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 177 :=
      A033677_gt_sq (n := 177) (g := 2) (by norm_num)
    omega⟩

lemma tbl_178 : ∃ p : ℕ, p.Prime ∧ 178 < p ∧ p < 178 + OMA.S_oeis_a090680.A033677 178 :=
  ⟨179, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 178 :=
      A033677_gt_sq (n := 178) (g := 1) (by norm_num)
    omega⟩

lemma tbl_179 : ∃ p : ℕ, p.Prime ∧ 179 < p ∧ p < 179 + OMA.S_oeis_a090680.A033677 179 :=
  ⟨181, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 179 :=
      A033677_gt_sq (n := 179) (g := 2) (by norm_num)
    omega⟩

lemma tbl_180 : ∃ p : ℕ, p.Prime ∧ 180 < p ∧ p < 180 + OMA.S_oeis_a090680.A033677 180 :=
  ⟨181, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 180 :=
      A033677_gt_sq (n := 180) (g := 1) (by norm_num)
    omega⟩

lemma tbl_181 : ∃ p : ℕ, p.Prime ∧ 181 < p ∧ p < 181 + OMA.S_oeis_a090680.A033677 181 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 181 :=
      A033677_gt_sq (n := 181) (g := 10) (by norm_num)
    omega⟩

lemma tbl_182 : ∃ p : ℕ, p.Prime ∧ 182 < p ∧ p < 182 + OMA.S_oeis_a090680.A033677 182 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 182 :=
      A033677_gt_sq (n := 182) (g := 9) (by norm_num)
    omega⟩

lemma tbl_183 : ∃ p : ℕ, p.Prime ∧ 183 < p ∧ p < 183 + OMA.S_oeis_a090680.A033677 183 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 183 :=
      A033677_gt_sq (n := 183) (g := 8) (by norm_num)
    omega⟩

lemma tbl_184 : ∃ p : ℕ, p.Prime ∧ 184 < p ∧ p < 184 + OMA.S_oeis_a090680.A033677 184 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 184 :=
      A033677_gt_sq (n := 184) (g := 7) (by norm_num)
    omega⟩

lemma tbl_185 : ∃ p : ℕ, p.Prime ∧ 185 < p ∧ p < 185 + OMA.S_oeis_a090680.A033677 185 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 185 :=
      A033677_gt_sq (n := 185) (g := 6) (by norm_num)
    omega⟩

lemma tbl_186 : ∃ p : ℕ, p.Prime ∧ 186 < p ∧ p < 186 + OMA.S_oeis_a090680.A033677 186 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 186 :=
      A033677_gt_sq (n := 186) (g := 5) (by norm_num)
    omega⟩

lemma tbl_187 : ∃ p : ℕ, p.Prime ∧ 187 < p ∧ p < 187 + OMA.S_oeis_a090680.A033677 187 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 187 :=
      A033677_gt_sq (n := 187) (g := 4) (by norm_num)
    omega⟩

lemma tbl_188 : ∃ p : ℕ, p.Prime ∧ 188 < p ∧ p < 188 + OMA.S_oeis_a090680.A033677 188 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 188 :=
      A033677_gt_sq (n := 188) (g := 3) (by norm_num)
    omega⟩

lemma tbl_189 : ∃ p : ℕ, p.Prime ∧ 189 < p ∧ p < 189 + OMA.S_oeis_a090680.A033677 189 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 189 :=
      A033677_gt_sq (n := 189) (g := 2) (by norm_num)
    omega⟩

lemma tbl_190 : ∃ p : ℕ, p.Prime ∧ 190 < p ∧ p < 190 + OMA.S_oeis_a090680.A033677 190 :=
  ⟨191, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 190 :=
      A033677_gt_sq (n := 190) (g := 1) (by norm_num)
    omega⟩

lemma tbl_191 : ∃ p : ℕ, p.Prime ∧ 191 < p ∧ p < 191 + OMA.S_oeis_a090680.A033677 191 :=
  ⟨193, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 191 :=
      A033677_gt_sq (n := 191) (g := 2) (by norm_num)
    omega⟩

lemma tbl_192 : ∃ p : ℕ, p.Prime ∧ 192 < p ∧ p < 192 + OMA.S_oeis_a090680.A033677 192 :=
  ⟨193, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 192 :=
      A033677_gt_sq (n := 192) (g := 1) (by norm_num)
    omega⟩

lemma tbl_193 : ∃ p : ℕ, p.Prime ∧ 193 < p ∧ p < 193 + OMA.S_oeis_a090680.A033677 193 :=
  ⟨197, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 193 :=
      A033677_gt_sq (n := 193) (g := 4) (by norm_num)
    omega⟩

lemma tbl_194 : ∃ p : ℕ, p.Prime ∧ 194 < p ∧ p < 194 + OMA.S_oeis_a090680.A033677 194 :=
  ⟨197, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 194 :=
      A033677_gt_sq (n := 194) (g := 3) (by norm_num)
    omega⟩

lemma tbl_195 : ∃ p : ℕ, p.Prime ∧ 195 < p ∧ p < 195 + OMA.S_oeis_a090680.A033677 195 :=
  ⟨197, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 195 :=
      A033677_gt_sq (n := 195) (g := 2) (by norm_num)
    omega⟩

lemma tbl_196 : ∃ p : ℕ, p.Prime ∧ 196 < p ∧ p < 196 + OMA.S_oeis_a090680.A033677 196 :=
  ⟨197, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 196 :=
      A033677_gt_sq (n := 196) (g := 1) (by norm_num)
    omega⟩

lemma tbl_197 : ∃ p : ℕ, p.Prime ∧ 197 < p ∧ p < 197 + OMA.S_oeis_a090680.A033677 197 :=
  ⟨199, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 197 :=
      A033677_gt_sq (n := 197) (g := 2) (by norm_num)
    omega⟩

lemma tbl_198 : ∃ p : ℕ, p.Prime ∧ 198 < p ∧ p < 198 + OMA.S_oeis_a090680.A033677 198 :=
  ⟨199, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 198 :=
      A033677_gt_sq (n := 198) (g := 1) (by norm_num)
    omega⟩

lemma tbl_199 : ∃ p : ℕ, p.Prime ∧ 199 < p ∧ p < 199 + OMA.S_oeis_a090680.A033677 199 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 199 :=
      A033677_gt_sq (n := 199) (g := 12) (by norm_num)
    omega⟩

lemma tbl_200 : ∃ p : ℕ, p.Prime ∧ 200 < p ∧ p < 200 + OMA.S_oeis_a090680.A033677 200 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 200 :=
      A033677_gt_sq (n := 200) (g := 11) (by norm_num)
    omega⟩

lemma tbl_201 : ∃ p : ℕ, p.Prime ∧ 201 < p ∧ p < 201 + OMA.S_oeis_a090680.A033677 201 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 201 :=
      A033677_gt_sq (n := 201) (g := 10) (by norm_num)
    omega⟩

lemma tbl_202 : ∃ p : ℕ, p.Prime ∧ 202 < p ∧ p < 202 + OMA.S_oeis_a090680.A033677 202 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 202 :=
      A033677_gt_sq (n := 202) (g := 9) (by norm_num)
    omega⟩

lemma tbl_203 : ∃ p : ℕ, p.Prime ∧ 203 < p ∧ p < 203 + OMA.S_oeis_a090680.A033677 203 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 203 :=
      A033677_gt_sq (n := 203) (g := 8) (by norm_num)
    omega⟩

lemma tbl_204 : ∃ p : ℕ, p.Prime ∧ 204 < p ∧ p < 204 + OMA.S_oeis_a090680.A033677 204 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 204 :=
      A033677_gt_sq (n := 204) (g := 7) (by norm_num)
    omega⟩

lemma tbl_205 : ∃ p : ℕ, p.Prime ∧ 205 < p ∧ p < 205 + OMA.S_oeis_a090680.A033677 205 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 205 :=
      A033677_gt_sq (n := 205) (g := 6) (by norm_num)
    omega⟩

lemma tbl_206 : ∃ p : ℕ, p.Prime ∧ 206 < p ∧ p < 206 + OMA.S_oeis_a090680.A033677 206 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 206 :=
      A033677_gt_sq (n := 206) (g := 5) (by norm_num)
    omega⟩

lemma tbl_207 : ∃ p : ℕ, p.Prime ∧ 207 < p ∧ p < 207 + OMA.S_oeis_a090680.A033677 207 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 207 :=
      A033677_gt_sq (n := 207) (g := 4) (by norm_num)
    omega⟩

lemma tbl_208 : ∃ p : ℕ, p.Prime ∧ 208 < p ∧ p < 208 + OMA.S_oeis_a090680.A033677 208 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 208 :=
      A033677_gt_sq (n := 208) (g := 3) (by norm_num)
    omega⟩

lemma tbl_209 : ∃ p : ℕ, p.Prime ∧ 209 < p ∧ p < 209 + OMA.S_oeis_a090680.A033677 209 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 209 :=
      A033677_gt_sq (n := 209) (g := 2) (by norm_num)
    omega⟩

lemma tbl_210 : ∃ p : ℕ, p.Prime ∧ 210 < p ∧ p < 210 + OMA.S_oeis_a090680.A033677 210 :=
  ⟨211, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 210 :=
      A033677_gt_sq (n := 210) (g := 1) (by norm_num)
    omega⟩

lemma tbl_211 : ∃ p : ℕ, p.Prime ∧ 211 < p ∧ p < 211 + OMA.S_oeis_a090680.A033677 211 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 211 :=
      A033677_gt_sq (n := 211) (g := 12) (by norm_num)
    omega⟩

lemma tbl_212 : ∃ p : ℕ, p.Prime ∧ 212 < p ∧ p < 212 + OMA.S_oeis_a090680.A033677 212 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 212 :=
      A033677_gt_sq (n := 212) (g := 11) (by norm_num)
    omega⟩

lemma tbl_213 : ∃ p : ℕ, p.Prime ∧ 213 < p ∧ p < 213 + OMA.S_oeis_a090680.A033677 213 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 213 :=
      A033677_gt_sq (n := 213) (g := 10) (by norm_num)
    omega⟩

lemma tbl_214 : ∃ p : ℕ, p.Prime ∧ 214 < p ∧ p < 214 + OMA.S_oeis_a090680.A033677 214 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 214 :=
      A033677_gt_sq (n := 214) (g := 9) (by norm_num)
    omega⟩

lemma tbl_215 : ∃ p : ℕ, p.Prime ∧ 215 < p ∧ p < 215 + OMA.S_oeis_a090680.A033677 215 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 215 :=
      A033677_gt_sq (n := 215) (g := 8) (by norm_num)
    omega⟩

lemma tbl_216 : ∃ p : ℕ, p.Prime ∧ 216 < p ∧ p < 216 + OMA.S_oeis_a090680.A033677 216 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 216 :=
      A033677_gt_sq (n := 216) (g := 7) (by norm_num)
    omega⟩

lemma tbl_217 : ∃ p : ℕ, p.Prime ∧ 217 < p ∧ p < 217 + OMA.S_oeis_a090680.A033677 217 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 217 :=
      A033677_gt_sq (n := 217) (g := 6) (by norm_num)
    omega⟩

lemma tbl_218 : ∃ p : ℕ, p.Prime ∧ 218 < p ∧ p < 218 + OMA.S_oeis_a090680.A033677 218 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 218 :=
      A033677_gt_sq (n := 218) (g := 5) (by norm_num)
    omega⟩

lemma tbl_219 : ∃ p : ℕ, p.Prime ∧ 219 < p ∧ p < 219 + OMA.S_oeis_a090680.A033677 219 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 219 :=
      A033677_gt_sq (n := 219) (g := 4) (by norm_num)
    omega⟩

lemma tbl_220 : ∃ p : ℕ, p.Prime ∧ 220 < p ∧ p < 220 + OMA.S_oeis_a090680.A033677 220 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 220 :=
      A033677_gt_sq (n := 220) (g := 3) (by norm_num)
    omega⟩

lemma tbl_221 : ∃ p : ℕ, p.Prime ∧ 221 < p ∧ p < 221 + OMA.S_oeis_a090680.A033677 221 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 221 :=
      A033677_gt_sq (n := 221) (g := 2) (by norm_num)
    omega⟩

lemma tbl_222 : ∃ p : ℕ, p.Prime ∧ 222 < p ∧ p < 222 + OMA.S_oeis_a090680.A033677 222 :=
  ⟨223, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 222 :=
      A033677_gt_sq (n := 222) (g := 1) (by norm_num)
    omega⟩

lemma tbl_223 : ∃ p : ℕ, p.Prime ∧ 223 < p ∧ p < 223 + OMA.S_oeis_a090680.A033677 223 :=
  ⟨227, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 223 :=
      A033677_gt_sq (n := 223) (g := 4) (by norm_num)
    omega⟩

lemma tbl_224 : ∃ p : ℕ, p.Prime ∧ 224 < p ∧ p < 224 + OMA.S_oeis_a090680.A033677 224 :=
  ⟨227, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 224 :=
      A033677_gt_sq (n := 224) (g := 3) (by norm_num)
    omega⟩

lemma tbl_225 : ∃ p : ℕ, p.Prime ∧ 225 < p ∧ p < 225 + OMA.S_oeis_a090680.A033677 225 :=
  ⟨227, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 225 :=
      A033677_gt_sq (n := 225) (g := 2) (by norm_num)
    omega⟩

lemma tbl_226 : ∃ p : ℕ, p.Prime ∧ 226 < p ∧ p < 226 + OMA.S_oeis_a090680.A033677 226 :=
  ⟨227, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 226 :=
      A033677_gt_sq (n := 226) (g := 1) (by norm_num)
    omega⟩

lemma tbl_227 : ∃ p : ℕ, p.Prime ∧ 227 < p ∧ p < 227 + OMA.S_oeis_a090680.A033677 227 :=
  ⟨229, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 227 :=
      A033677_gt_sq (n := 227) (g := 2) (by norm_num)
    omega⟩

lemma tbl_228 : ∃ p : ℕ, p.Prime ∧ 228 < p ∧ p < 228 + OMA.S_oeis_a090680.A033677 228 :=
  ⟨229, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 228 :=
      A033677_gt_sq (n := 228) (g := 1) (by norm_num)
    omega⟩

lemma tbl_229 : ∃ p : ℕ, p.Prime ∧ 229 < p ∧ p < 229 + OMA.S_oeis_a090680.A033677 229 :=
  ⟨233, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 229 :=
      A033677_gt_sq (n := 229) (g := 4) (by norm_num)
    omega⟩

lemma tbl_230 : ∃ p : ℕ, p.Prime ∧ 230 < p ∧ p < 230 + OMA.S_oeis_a090680.A033677 230 :=
  ⟨233, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 230 :=
      A033677_gt_sq (n := 230) (g := 3) (by norm_num)
    omega⟩

lemma tbl_231 : ∃ p : ℕ, p.Prime ∧ 231 < p ∧ p < 231 + OMA.S_oeis_a090680.A033677 231 :=
  ⟨233, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 231 :=
      A033677_gt_sq (n := 231) (g := 2) (by norm_num)
    omega⟩

lemma tbl_232 : ∃ p : ℕ, p.Prime ∧ 232 < p ∧ p < 232 + OMA.S_oeis_a090680.A033677 232 :=
  ⟨233, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 232 :=
      A033677_gt_sq (n := 232) (g := 1) (by norm_num)
    omega⟩

lemma tbl_233 : ∃ p : ℕ, p.Prime ∧ 233 < p ∧ p < 233 + OMA.S_oeis_a090680.A033677 233 :=
  ⟨239, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 233 :=
      A033677_gt_sq (n := 233) (g := 6) (by norm_num)
    omega⟩

lemma tbl_234 : ∃ p : ℕ, p.Prime ∧ 234 < p ∧ p < 234 + OMA.S_oeis_a090680.A033677 234 :=
  ⟨239, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 234 :=
      A033677_gt_sq (n := 234) (g := 5) (by norm_num)
    omega⟩

lemma tbl_235 : ∃ p : ℕ, p.Prime ∧ 235 < p ∧ p < 235 + OMA.S_oeis_a090680.A033677 235 :=
  ⟨239, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 235 :=
      A033677_gt_sq (n := 235) (g := 4) (by norm_num)
    omega⟩

lemma tbl_236 : ∃ p : ℕ, p.Prime ∧ 236 < p ∧ p < 236 + OMA.S_oeis_a090680.A033677 236 :=
  ⟨239, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 236 :=
      A033677_gt_sq (n := 236) (g := 3) (by norm_num)
    omega⟩

lemma tbl_237 : ∃ p : ℕ, p.Prime ∧ 237 < p ∧ p < 237 + OMA.S_oeis_a090680.A033677 237 :=
  ⟨239, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 237 :=
      A033677_gt_sq (n := 237) (g := 2) (by norm_num)
    omega⟩

lemma tbl_238 : ∃ p : ℕ, p.Prime ∧ 238 < p ∧ p < 238 + OMA.S_oeis_a090680.A033677 238 :=
  ⟨239, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 238 :=
      A033677_gt_sq (n := 238) (g := 1) (by norm_num)
    omega⟩

lemma tbl_239 : ∃ p : ℕ, p.Prime ∧ 239 < p ∧ p < 239 + OMA.S_oeis_a090680.A033677 239 :=
  ⟨241, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 239 :=
      A033677_gt_sq (n := 239) (g := 2) (by norm_num)
    omega⟩

lemma tbl_240 : ∃ p : ℕ, p.Prime ∧ 240 < p ∧ p < 240 + OMA.S_oeis_a090680.A033677 240 :=
  ⟨241, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 240 :=
      A033677_gt_sq (n := 240) (g := 1) (by norm_num)
    omega⟩

lemma tbl_241 : ∃ p : ℕ, p.Prime ∧ 241 < p ∧ p < 241 + OMA.S_oeis_a090680.A033677 241 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 241 :=
      A033677_gt_sq (n := 241) (g := 10) (by norm_num)
    omega⟩

lemma tbl_242 : ∃ p : ℕ, p.Prime ∧ 242 < p ∧ p < 242 + OMA.S_oeis_a090680.A033677 242 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 242 :=
      A033677_gt_sq (n := 242) (g := 9) (by norm_num)
    omega⟩

lemma tbl_243 : ∃ p : ℕ, p.Prime ∧ 243 < p ∧ p < 243 + OMA.S_oeis_a090680.A033677 243 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 243 :=
      A033677_gt_sq (n := 243) (g := 8) (by norm_num)
    omega⟩

lemma tbl_244 : ∃ p : ℕ, p.Prime ∧ 244 < p ∧ p < 244 + OMA.S_oeis_a090680.A033677 244 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 244 :=
      A033677_gt_sq (n := 244) (g := 7) (by norm_num)
    omega⟩

lemma tbl_245 : ∃ p : ℕ, p.Prime ∧ 245 < p ∧ p < 245 + OMA.S_oeis_a090680.A033677 245 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 245 :=
      A033677_gt_sq (n := 245) (g := 6) (by norm_num)
    omega⟩

lemma tbl_246 : ∃ p : ℕ, p.Prime ∧ 246 < p ∧ p < 246 + OMA.S_oeis_a090680.A033677 246 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 246 :=
      A033677_gt_sq (n := 246) (g := 5) (by norm_num)
    omega⟩

lemma tbl_247 : ∃ p : ℕ, p.Prime ∧ 247 < p ∧ p < 247 + OMA.S_oeis_a090680.A033677 247 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 247 :=
      A033677_gt_sq (n := 247) (g := 4) (by norm_num)
    omega⟩

lemma tbl_248 : ∃ p : ℕ, p.Prime ∧ 248 < p ∧ p < 248 + OMA.S_oeis_a090680.A033677 248 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 248 :=
      A033677_gt_sq (n := 248) (g := 3) (by norm_num)
    omega⟩

lemma tbl_249 : ∃ p : ℕ, p.Prime ∧ 249 < p ∧ p < 249 + OMA.S_oeis_a090680.A033677 249 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 249 :=
      A033677_gt_sq (n := 249) (g := 2) (by norm_num)
    omega⟩

lemma tbl_250 : ∃ p : ℕ, p.Prime ∧ 250 < p ∧ p < 250 + OMA.S_oeis_a090680.A033677 250 :=
  ⟨251, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 250 :=
      A033677_gt_sq (n := 250) (g := 1) (by norm_num)
    omega⟩

lemma tbl_251 : ∃ p : ℕ, p.Prime ∧ 251 < p ∧ p < 251 + OMA.S_oeis_a090680.A033677 251 :=
  ⟨257, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 251 :=
      A033677_gt_sq (n := 251) (g := 6) (by norm_num)
    omega⟩

lemma tbl_252 : ∃ p : ℕ, p.Prime ∧ 252 < p ∧ p < 252 + OMA.S_oeis_a090680.A033677 252 :=
  ⟨257, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 252 :=
      A033677_gt_sq (n := 252) (g := 5) (by norm_num)
    omega⟩

lemma tbl_253 : ∃ p : ℕ, p.Prime ∧ 253 < p ∧ p < 253 + OMA.S_oeis_a090680.A033677 253 :=
  ⟨257, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 253 :=
      A033677_gt_sq (n := 253) (g := 4) (by norm_num)
    omega⟩

lemma tbl_254 : ∃ p : ℕ, p.Prime ∧ 254 < p ∧ p < 254 + OMA.S_oeis_a090680.A033677 254 :=
  ⟨257, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 254 :=
      A033677_gt_sq (n := 254) (g := 3) (by norm_num)
    omega⟩

lemma tbl_255 : ∃ p : ℕ, p.Prime ∧ 255 < p ∧ p < 255 + OMA.S_oeis_a090680.A033677 255 :=
  ⟨257, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 255 :=
      A033677_gt_sq (n := 255) (g := 2) (by norm_num)
    omega⟩

lemma tbl_256 : ∃ p : ℕ, p.Prime ∧ 256 < p ∧ p < 256 + OMA.S_oeis_a090680.A033677 256 :=
  ⟨257, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 256 :=
      A033677_gt_sq (n := 256) (g := 1) (by norm_num)
    omega⟩

lemma tbl_257 : ∃ p : ℕ, p.Prime ∧ 257 < p ∧ p < 257 + OMA.S_oeis_a090680.A033677 257 :=
  ⟨263, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 257 :=
      A033677_gt_sq (n := 257) (g := 6) (by norm_num)
    omega⟩

lemma tbl_258 : ∃ p : ℕ, p.Prime ∧ 258 < p ∧ p < 258 + OMA.S_oeis_a090680.A033677 258 :=
  ⟨263, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 258 :=
      A033677_gt_sq (n := 258) (g := 5) (by norm_num)
    omega⟩

lemma tbl_259 : ∃ p : ℕ, p.Prime ∧ 259 < p ∧ p < 259 + OMA.S_oeis_a090680.A033677 259 :=
  ⟨263, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 259 :=
      A033677_gt_sq (n := 259) (g := 4) (by norm_num)
    omega⟩

lemma tbl_260 : ∃ p : ℕ, p.Prime ∧ 260 < p ∧ p < 260 + OMA.S_oeis_a090680.A033677 260 :=
  ⟨263, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 260 :=
      A033677_gt_sq (n := 260) (g := 3) (by norm_num)
    omega⟩

lemma tbl_261 : ∃ p : ℕ, p.Prime ∧ 261 < p ∧ p < 261 + OMA.S_oeis_a090680.A033677 261 :=
  ⟨263, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 261 :=
      A033677_gt_sq (n := 261) (g := 2) (by norm_num)
    omega⟩

lemma tbl_262 : ∃ p : ℕ, p.Prime ∧ 262 < p ∧ p < 262 + OMA.S_oeis_a090680.A033677 262 :=
  ⟨263, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 262 :=
      A033677_gt_sq (n := 262) (g := 1) (by norm_num)
    omega⟩

lemma tbl_263 : ∃ p : ℕ, p.Prime ∧ 263 < p ∧ p < 263 + OMA.S_oeis_a090680.A033677 263 :=
  ⟨269, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 263 :=
      A033677_gt_sq (n := 263) (g := 6) (by norm_num)
    omega⟩

lemma tbl_264 : ∃ p : ℕ, p.Prime ∧ 264 < p ∧ p < 264 + OMA.S_oeis_a090680.A033677 264 :=
  ⟨269, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 264 :=
      A033677_gt_sq (n := 264) (g := 5) (by norm_num)
    omega⟩

lemma tbl_265 : ∃ p : ℕ, p.Prime ∧ 265 < p ∧ p < 265 + OMA.S_oeis_a090680.A033677 265 :=
  ⟨269, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 265 :=
      A033677_gt_sq (n := 265) (g := 4) (by norm_num)
    omega⟩

lemma tbl_266 : ∃ p : ℕ, p.Prime ∧ 266 < p ∧ p < 266 + OMA.S_oeis_a090680.A033677 266 :=
  ⟨269, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 266 :=
      A033677_gt_sq (n := 266) (g := 3) (by norm_num)
    omega⟩

lemma tbl_267 : ∃ p : ℕ, p.Prime ∧ 267 < p ∧ p < 267 + OMA.S_oeis_a090680.A033677 267 :=
  ⟨269, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 267 :=
      A033677_gt_sq (n := 267) (g := 2) (by norm_num)
    omega⟩

lemma tbl_268 : ∃ p : ℕ, p.Prime ∧ 268 < p ∧ p < 268 + OMA.S_oeis_a090680.A033677 268 :=
  ⟨269, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 268 :=
      A033677_gt_sq (n := 268) (g := 1) (by norm_num)
    omega⟩

lemma tbl_269 : ∃ p : ℕ, p.Prime ∧ 269 < p ∧ p < 269 + OMA.S_oeis_a090680.A033677 269 :=
  ⟨271, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 269 :=
      A033677_gt_sq (n := 269) (g := 2) (by norm_num)
    omega⟩

lemma tbl_270 : ∃ p : ℕ, p.Prime ∧ 270 < p ∧ p < 270 + OMA.S_oeis_a090680.A033677 270 :=
  ⟨271, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 270 :=
      A033677_gt_sq (n := 270) (g := 1) (by norm_num)
    omega⟩

lemma tbl_271 : ∃ p : ℕ, p.Prime ∧ 271 < p ∧ p < 271 + OMA.S_oeis_a090680.A033677 271 :=
  ⟨277, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 271 :=
      A033677_gt_sq (n := 271) (g := 6) (by norm_num)
    omega⟩

lemma tbl_272 : ∃ p : ℕ, p.Prime ∧ 272 < p ∧ p < 272 + OMA.S_oeis_a090680.A033677 272 :=
  ⟨277, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 272 :=
      A033677_gt_sq (n := 272) (g := 5) (by norm_num)
    omega⟩

lemma tbl_273 : ∃ p : ℕ, p.Prime ∧ 273 < p ∧ p < 273 + OMA.S_oeis_a090680.A033677 273 :=
  ⟨277, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 273 :=
      A033677_gt_sq (n := 273) (g := 4) (by norm_num)
    omega⟩

lemma tbl_274 : ∃ p : ℕ, p.Prime ∧ 274 < p ∧ p < 274 + OMA.S_oeis_a090680.A033677 274 :=
  ⟨277, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 274 :=
      A033677_gt_sq (n := 274) (g := 3) (by norm_num)
    omega⟩

lemma tbl_275 : ∃ p : ℕ, p.Prime ∧ 275 < p ∧ p < 275 + OMA.S_oeis_a090680.A033677 275 :=
  ⟨277, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 275 :=
      A033677_gt_sq (n := 275) (g := 2) (by norm_num)
    omega⟩

lemma tbl_276 : ∃ p : ℕ, p.Prime ∧ 276 < p ∧ p < 276 + OMA.S_oeis_a090680.A033677 276 :=
  ⟨277, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 276 :=
      A033677_gt_sq (n := 276) (g := 1) (by norm_num)
    omega⟩

lemma tbl_277 : ∃ p : ℕ, p.Prime ∧ 277 < p ∧ p < 277 + OMA.S_oeis_a090680.A033677 277 :=
  ⟨281, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 277 :=
      A033677_gt_sq (n := 277) (g := 4) (by norm_num)
    omega⟩

lemma tbl_278 : ∃ p : ℕ, p.Prime ∧ 278 < p ∧ p < 278 + OMA.S_oeis_a090680.A033677 278 :=
  ⟨281, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 278 :=
      A033677_gt_sq (n := 278) (g := 3) (by norm_num)
    omega⟩

lemma tbl_279 : ∃ p : ℕ, p.Prime ∧ 279 < p ∧ p < 279 + OMA.S_oeis_a090680.A033677 279 :=
  ⟨281, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 279 :=
      A033677_gt_sq (n := 279) (g := 2) (by norm_num)
    omega⟩

lemma tbl_280 : ∃ p : ℕ, p.Prime ∧ 280 < p ∧ p < 280 + OMA.S_oeis_a090680.A033677 280 :=
  ⟨281, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 280 :=
      A033677_gt_sq (n := 280) (g := 1) (by norm_num)
    omega⟩

lemma tbl_281 : ∃ p : ℕ, p.Prime ∧ 281 < p ∧ p < 281 + OMA.S_oeis_a090680.A033677 281 :=
  ⟨283, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 281 :=
      A033677_gt_sq (n := 281) (g := 2) (by norm_num)
    omega⟩

lemma tbl_282 : ∃ p : ℕ, p.Prime ∧ 282 < p ∧ p < 282 + OMA.S_oeis_a090680.A033677 282 :=
  ⟨283, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 282 :=
      A033677_gt_sq (n := 282) (g := 1) (by norm_num)
    omega⟩

lemma tbl_283 : ∃ p : ℕ, p.Prime ∧ 283 < p ∧ p < 283 + OMA.S_oeis_a090680.A033677 283 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 283 :=
      A033677_gt_sq (n := 283) (g := 10) (by norm_num)
    omega⟩

lemma tbl_284 : ∃ p : ℕ, p.Prime ∧ 284 < p ∧ p < 284 + OMA.S_oeis_a090680.A033677 284 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 284 :=
      A033677_gt_sq (n := 284) (g := 9) (by norm_num)
    omega⟩

lemma tbl_285 : ∃ p : ℕ, p.Prime ∧ 285 < p ∧ p < 285 + OMA.S_oeis_a090680.A033677 285 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 285 :=
      A033677_gt_sq (n := 285) (g := 8) (by norm_num)
    omega⟩

lemma tbl_286 : ∃ p : ℕ, p.Prime ∧ 286 < p ∧ p < 286 + OMA.S_oeis_a090680.A033677 286 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 286 :=
      A033677_gt_sq (n := 286) (g := 7) (by norm_num)
    omega⟩

lemma tbl_287 : ∃ p : ℕ, p.Prime ∧ 287 < p ∧ p < 287 + OMA.S_oeis_a090680.A033677 287 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 287 :=
      A033677_gt_sq (n := 287) (g := 6) (by norm_num)
    omega⟩

lemma tbl_288 : ∃ p : ℕ, p.Prime ∧ 288 < p ∧ p < 288 + OMA.S_oeis_a090680.A033677 288 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 288 :=
      A033677_gt_sq (n := 288) (g := 5) (by norm_num)
    omega⟩

lemma tbl_289 : ∃ p : ℕ, p.Prime ∧ 289 < p ∧ p < 289 + OMA.S_oeis_a090680.A033677 289 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 289 :=
      A033677_gt_sq (n := 289) (g := 4) (by norm_num)
    omega⟩

lemma tbl_290 : ∃ p : ℕ, p.Prime ∧ 290 < p ∧ p < 290 + OMA.S_oeis_a090680.A033677 290 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 290 :=
      A033677_gt_sq (n := 290) (g := 3) (by norm_num)
    omega⟩

lemma tbl_291 : ∃ p : ℕ, p.Prime ∧ 291 < p ∧ p < 291 + OMA.S_oeis_a090680.A033677 291 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 291 :=
      A033677_gt_sq (n := 291) (g := 2) (by norm_num)
    omega⟩

lemma tbl_292 : ∃ p : ℕ, p.Prime ∧ 292 < p ∧ p < 292 + OMA.S_oeis_a090680.A033677 292 :=
  ⟨293, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 292 :=
      A033677_gt_sq (n := 292) (g := 1) (by norm_num)
    omega⟩

lemma tbl_293 : ∃ p : ℕ, p.Prime ∧ 293 < p ∧ p < 293 + OMA.S_oeis_a090680.A033677 293 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 14 < OMA.S_oeis_a090680.A033677 293 :=
      A033677_gt_sq (n := 293) (g := 14) (by norm_num)
    omega⟩

lemma tbl_294 : ∃ p : ℕ, p.Prime ∧ 294 < p ∧ p < 294 + OMA.S_oeis_a090680.A033677 294 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 13 < OMA.S_oeis_a090680.A033677 294 :=
      A033677_gt_sq (n := 294) (g := 13) (by norm_num)
    omega⟩

lemma tbl_295 : ∃ p : ℕ, p.Prime ∧ 295 < p ∧ p < 295 + OMA.S_oeis_a090680.A033677 295 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 295 :=
      A033677_gt_sq (n := 295) (g := 12) (by norm_num)
    omega⟩

lemma tbl_296 : ∃ p : ℕ, p.Prime ∧ 296 < p ∧ p < 296 + OMA.S_oeis_a090680.A033677 296 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 296 :=
      A033677_gt_sq (n := 296) (g := 11) (by norm_num)
    omega⟩

lemma tbl_297 : ∃ p : ℕ, p.Prime ∧ 297 < p ∧ p < 297 + OMA.S_oeis_a090680.A033677 297 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 297 :=
      A033677_gt_sq (n := 297) (g := 10) (by norm_num)
    omega⟩

lemma tbl_298 : ∃ p : ℕ, p.Prime ∧ 298 < p ∧ p < 298 + OMA.S_oeis_a090680.A033677 298 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 298 :=
      A033677_gt_sq (n := 298) (g := 9) (by norm_num)
    omega⟩

lemma tbl_299 : ∃ p : ℕ, p.Prime ∧ 299 < p ∧ p < 299 + OMA.S_oeis_a090680.A033677 299 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 299 :=
      A033677_gt_sq (n := 299) (g := 8) (by norm_num)
    omega⟩

lemma tbl_300 : ∃ p : ℕ, p.Prime ∧ 300 < p ∧ p < 300 + OMA.S_oeis_a090680.A033677 300 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 300 :=
      A033677_gt_sq (n := 300) (g := 7) (by norm_num)
    omega⟩

lemma tbl_301 : ∃ p : ℕ, p.Prime ∧ 301 < p ∧ p < 301 + OMA.S_oeis_a090680.A033677 301 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 301 :=
      A033677_gt_sq (n := 301) (g := 6) (by norm_num)
    omega⟩

lemma tbl_302 : ∃ p : ℕ, p.Prime ∧ 302 < p ∧ p < 302 + OMA.S_oeis_a090680.A033677 302 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 302 :=
      A033677_gt_sq (n := 302) (g := 5) (by norm_num)
    omega⟩

lemma tbl_303 : ∃ p : ℕ, p.Prime ∧ 303 < p ∧ p < 303 + OMA.S_oeis_a090680.A033677 303 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 303 :=
      A033677_gt_sq (n := 303) (g := 4) (by norm_num)
    omega⟩

lemma tbl_304 : ∃ p : ℕ, p.Prime ∧ 304 < p ∧ p < 304 + OMA.S_oeis_a090680.A033677 304 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 304 :=
      A033677_gt_sq (n := 304) (g := 3) (by norm_num)
    omega⟩

lemma tbl_305 : ∃ p : ℕ, p.Prime ∧ 305 < p ∧ p < 305 + OMA.S_oeis_a090680.A033677 305 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 305 :=
      A033677_gt_sq (n := 305) (g := 2) (by norm_num)
    omega⟩

lemma tbl_306 : ∃ p : ℕ, p.Prime ∧ 306 < p ∧ p < 306 + OMA.S_oeis_a090680.A033677 306 :=
  ⟨307, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 306 :=
      A033677_gt_sq (n := 306) (g := 1) (by norm_num)
    omega⟩

lemma tbl_307 : ∃ p : ℕ, p.Prime ∧ 307 < p ∧ p < 307 + OMA.S_oeis_a090680.A033677 307 :=
  ⟨311, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 307 :=
      A033677_gt_sq (n := 307) (g := 4) (by norm_num)
    omega⟩

lemma tbl_308 : ∃ p : ℕ, p.Prime ∧ 308 < p ∧ p < 308 + OMA.S_oeis_a090680.A033677 308 :=
  ⟨311, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 308 :=
      A033677_gt_sq (n := 308) (g := 3) (by norm_num)
    omega⟩

lemma tbl_309 : ∃ p : ℕ, p.Prime ∧ 309 < p ∧ p < 309 + OMA.S_oeis_a090680.A033677 309 :=
  ⟨311, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 309 :=
      A033677_gt_sq (n := 309) (g := 2) (by norm_num)
    omega⟩

lemma tbl_310 : ∃ p : ℕ, p.Prime ∧ 310 < p ∧ p < 310 + OMA.S_oeis_a090680.A033677 310 :=
  ⟨311, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 310 :=
      A033677_gt_sq (n := 310) (g := 1) (by norm_num)
    omega⟩

lemma tbl_311 : ∃ p : ℕ, p.Prime ∧ 311 < p ∧ p < 311 + OMA.S_oeis_a090680.A033677 311 :=
  ⟨313, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 311 :=
      A033677_gt_sq (n := 311) (g := 2) (by norm_num)
    omega⟩

lemma tbl_312 : ∃ p : ℕ, p.Prime ∧ 312 < p ∧ p < 312 + OMA.S_oeis_a090680.A033677 312 :=
  ⟨313, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 312 :=
      A033677_gt_sq (n := 312) (g := 1) (by norm_num)
    omega⟩

lemma tbl_313 : ∃ p : ℕ, p.Prime ∧ 313 < p ∧ p < 313 + OMA.S_oeis_a090680.A033677 313 :=
  ⟨317, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 313 :=
      A033677_gt_sq (n := 313) (g := 4) (by norm_num)
    omega⟩

lemma tbl_314 : ∃ p : ℕ, p.Prime ∧ 314 < p ∧ p < 314 + OMA.S_oeis_a090680.A033677 314 :=
  ⟨317, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 314 :=
      A033677_gt_sq (n := 314) (g := 3) (by norm_num)
    omega⟩

lemma tbl_315 : ∃ p : ℕ, p.Prime ∧ 315 < p ∧ p < 315 + OMA.S_oeis_a090680.A033677 315 :=
  ⟨317, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 315 :=
      A033677_gt_sq (n := 315) (g := 2) (by norm_num)
    omega⟩

lemma tbl_316 : ∃ p : ℕ, p.Prime ∧ 316 < p ∧ p < 316 + OMA.S_oeis_a090680.A033677 316 :=
  ⟨317, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 316 :=
      A033677_gt_sq (n := 316) (g := 1) (by norm_num)
    omega⟩

lemma tbl_317 : ∃ p : ℕ, p.Prime ∧ 317 < p ∧ p < 317 + OMA.S_oeis_a090680.A033677 317 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 14 < OMA.S_oeis_a090680.A033677 317 :=
      A033677_gt_sq (n := 317) (g := 14) (by norm_num)
    omega⟩

lemma tbl_318 : ∃ p : ℕ, p.Prime ∧ 318 < p ∧ p < 318 + OMA.S_oeis_a090680.A033677 318 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 13 < OMA.S_oeis_a090680.A033677 318 :=
      A033677_gt_sq (n := 318) (g := 13) (by norm_num)
    omega⟩

lemma tbl_319 : ∃ p : ℕ, p.Prime ∧ 319 < p ∧ p < 319 + OMA.S_oeis_a090680.A033677 319 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 319 :=
      A033677_gt_sq (n := 319) (g := 12) (by norm_num)
    omega⟩

lemma tbl_320 : ∃ p : ℕ, p.Prime ∧ 320 < p ∧ p < 320 + OMA.S_oeis_a090680.A033677 320 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 320 :=
      A033677_gt_sq (n := 320) (g := 11) (by norm_num)
    omega⟩

lemma tbl_321 : ∃ p : ℕ, p.Prime ∧ 321 < p ∧ p < 321 + OMA.S_oeis_a090680.A033677 321 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 321 :=
      A033677_gt_sq (n := 321) (g := 10) (by norm_num)
    omega⟩

lemma tbl_322 : ∃ p : ℕ, p.Prime ∧ 322 < p ∧ p < 322 + OMA.S_oeis_a090680.A033677 322 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 322 :=
      A033677_gt_sq (n := 322) (g := 9) (by norm_num)
    omega⟩

lemma tbl_323 : ∃ p : ℕ, p.Prime ∧ 323 < p ∧ p < 323 + OMA.S_oeis_a090680.A033677 323 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 323 :=
      A033677_gt_sq (n := 323) (g := 8) (by norm_num)
    omega⟩

lemma tbl_324 : ∃ p : ℕ, p.Prime ∧ 324 < p ∧ p < 324 + OMA.S_oeis_a090680.A033677 324 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 324 :=
      A033677_gt_sq (n := 324) (g := 7) (by norm_num)
    omega⟩

lemma tbl_325 : ∃ p : ℕ, p.Prime ∧ 325 < p ∧ p < 325 + OMA.S_oeis_a090680.A033677 325 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 325 :=
      A033677_gt_sq (n := 325) (g := 6) (by norm_num)
    omega⟩

lemma tbl_326 : ∃ p : ℕ, p.Prime ∧ 326 < p ∧ p < 326 + OMA.S_oeis_a090680.A033677 326 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 326 :=
      A033677_gt_sq (n := 326) (g := 5) (by norm_num)
    omega⟩

lemma tbl_327 : ∃ p : ℕ, p.Prime ∧ 327 < p ∧ p < 327 + OMA.S_oeis_a090680.A033677 327 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 327 :=
      A033677_gt_sq (n := 327) (g := 4) (by norm_num)
    omega⟩

lemma tbl_328 : ∃ p : ℕ, p.Prime ∧ 328 < p ∧ p < 328 + OMA.S_oeis_a090680.A033677 328 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 328 :=
      A033677_gt_sq (n := 328) (g := 3) (by norm_num)
    omega⟩

lemma tbl_329 : ∃ p : ℕ, p.Prime ∧ 329 < p ∧ p < 329 + OMA.S_oeis_a090680.A033677 329 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 329 :=
      A033677_gt_sq (n := 329) (g := 2) (by norm_num)
    omega⟩

lemma tbl_330 : ∃ p : ℕ, p.Prime ∧ 330 < p ∧ p < 330 + OMA.S_oeis_a090680.A033677 330 :=
  ⟨331, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 330 :=
      A033677_gt_sq (n := 330) (g := 1) (by norm_num)
    omega⟩

lemma tbl_331 : ∃ p : ℕ, p.Prime ∧ 331 < p ∧ p < 331 + OMA.S_oeis_a090680.A033677 331 :=
  ⟨337, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 331 :=
      A033677_gt_sq (n := 331) (g := 6) (by norm_num)
    omega⟩

lemma tbl_332 : ∃ p : ℕ, p.Prime ∧ 332 < p ∧ p < 332 + OMA.S_oeis_a090680.A033677 332 :=
  ⟨337, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 332 :=
      A033677_gt_sq (n := 332) (g := 5) (by norm_num)
    omega⟩

lemma tbl_333 : ∃ p : ℕ, p.Prime ∧ 333 < p ∧ p < 333 + OMA.S_oeis_a090680.A033677 333 :=
  ⟨337, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 333 :=
      A033677_gt_sq (n := 333) (g := 4) (by norm_num)
    omega⟩

lemma tbl_334 : ∃ p : ℕ, p.Prime ∧ 334 < p ∧ p < 334 + OMA.S_oeis_a090680.A033677 334 :=
  ⟨337, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 334 :=
      A033677_gt_sq (n := 334) (g := 3) (by norm_num)
    omega⟩

lemma tbl_335 : ∃ p : ℕ, p.Prime ∧ 335 < p ∧ p < 335 + OMA.S_oeis_a090680.A033677 335 :=
  ⟨337, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 335 :=
      A033677_gt_sq (n := 335) (g := 2) (by norm_num)
    omega⟩

lemma tbl_336 : ∃ p : ℕ, p.Prime ∧ 336 < p ∧ p < 336 + OMA.S_oeis_a090680.A033677 336 :=
  ⟨337, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 336 :=
      A033677_gt_sq (n := 336) (g := 1) (by norm_num)
    omega⟩

lemma tbl_337 : ∃ p : ℕ, p.Prime ∧ 337 < p ∧ p < 337 + OMA.S_oeis_a090680.A033677 337 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 337 :=
      A033677_gt_sq (n := 337) (g := 10) (by norm_num)
    omega⟩

lemma tbl_338 : ∃ p : ℕ, p.Prime ∧ 338 < p ∧ p < 338 + OMA.S_oeis_a090680.A033677 338 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 338 :=
      A033677_gt_sq (n := 338) (g := 9) (by norm_num)
    omega⟩

lemma tbl_339 : ∃ p : ℕ, p.Prime ∧ 339 < p ∧ p < 339 + OMA.S_oeis_a090680.A033677 339 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 339 :=
      A033677_gt_sq (n := 339) (g := 8) (by norm_num)
    omega⟩

lemma tbl_340 : ∃ p : ℕ, p.Prime ∧ 340 < p ∧ p < 340 + OMA.S_oeis_a090680.A033677 340 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 340 :=
      A033677_gt_sq (n := 340) (g := 7) (by norm_num)
    omega⟩

lemma tbl_341 : ∃ p : ℕ, p.Prime ∧ 341 < p ∧ p < 341 + OMA.S_oeis_a090680.A033677 341 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 341 :=
      A033677_gt_sq (n := 341) (g := 6) (by norm_num)
    omega⟩

lemma tbl_342 : ∃ p : ℕ, p.Prime ∧ 342 < p ∧ p < 342 + OMA.S_oeis_a090680.A033677 342 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 342 :=
      A033677_gt_sq (n := 342) (g := 5) (by norm_num)
    omega⟩

lemma tbl_343 : ∃ p : ℕ, p.Prime ∧ 343 < p ∧ p < 343 + OMA.S_oeis_a090680.A033677 343 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 343 :=
      A033677_gt_sq (n := 343) (g := 4) (by norm_num)
    omega⟩

lemma tbl_344 : ∃ p : ℕ, p.Prime ∧ 344 < p ∧ p < 344 + OMA.S_oeis_a090680.A033677 344 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 344 :=
      A033677_gt_sq (n := 344) (g := 3) (by norm_num)
    omega⟩

lemma tbl_345 : ∃ p : ℕ, p.Prime ∧ 345 < p ∧ p < 345 + OMA.S_oeis_a090680.A033677 345 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 345 :=
      A033677_gt_sq (n := 345) (g := 2) (by norm_num)
    omega⟩

lemma tbl_346 : ∃ p : ℕ, p.Prime ∧ 346 < p ∧ p < 346 + OMA.S_oeis_a090680.A033677 346 :=
  ⟨347, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 346 :=
      A033677_gt_sq (n := 346) (g := 1) (by norm_num)
    omega⟩

lemma tbl_347 : ∃ p : ℕ, p.Prime ∧ 347 < p ∧ p < 347 + OMA.S_oeis_a090680.A033677 347 :=
  ⟨349, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 347 :=
      A033677_gt_sq (n := 347) (g := 2) (by norm_num)
    omega⟩

lemma tbl_348 : ∃ p : ℕ, p.Prime ∧ 348 < p ∧ p < 348 + OMA.S_oeis_a090680.A033677 348 :=
  ⟨349, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 348 :=
      A033677_gt_sq (n := 348) (g := 1) (by norm_num)
    omega⟩

lemma tbl_349 : ∃ p : ℕ, p.Prime ∧ 349 < p ∧ p < 349 + OMA.S_oeis_a090680.A033677 349 :=
  ⟨353, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 349 :=
      A033677_gt_sq (n := 349) (g := 4) (by norm_num)
    omega⟩

lemma tbl_350 : ∃ p : ℕ, p.Prime ∧ 350 < p ∧ p < 350 + OMA.S_oeis_a090680.A033677 350 :=
  ⟨353, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 350 :=
      A033677_gt_sq (n := 350) (g := 3) (by norm_num)
    omega⟩

lemma tbl_351 : ∃ p : ℕ, p.Prime ∧ 351 < p ∧ p < 351 + OMA.S_oeis_a090680.A033677 351 :=
  ⟨353, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 351 :=
      A033677_gt_sq (n := 351) (g := 2) (by norm_num)
    omega⟩

lemma tbl_352 : ∃ p : ℕ, p.Prime ∧ 352 < p ∧ p < 352 + OMA.S_oeis_a090680.A033677 352 :=
  ⟨353, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 352 :=
      A033677_gt_sq (n := 352) (g := 1) (by norm_num)
    omega⟩

lemma tbl_353 : ∃ p : ℕ, p.Prime ∧ 353 < p ∧ p < 353 + OMA.S_oeis_a090680.A033677 353 :=
  ⟨359, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 353 :=
      A033677_gt_sq (n := 353) (g := 6) (by norm_num)
    omega⟩

lemma tbl_354 : ∃ p : ℕ, p.Prime ∧ 354 < p ∧ p < 354 + OMA.S_oeis_a090680.A033677 354 :=
  ⟨359, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 354 :=
      A033677_gt_sq (n := 354) (g := 5) (by norm_num)
    omega⟩

lemma tbl_355 : ∃ p : ℕ, p.Prime ∧ 355 < p ∧ p < 355 + OMA.S_oeis_a090680.A033677 355 :=
  ⟨359, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 355 :=
      A033677_gt_sq (n := 355) (g := 4) (by norm_num)
    omega⟩

lemma tbl_356 : ∃ p : ℕ, p.Prime ∧ 356 < p ∧ p < 356 + OMA.S_oeis_a090680.A033677 356 :=
  ⟨359, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 356 :=
      A033677_gt_sq (n := 356) (g := 3) (by norm_num)
    omega⟩

lemma tbl_357 : ∃ p : ℕ, p.Prime ∧ 357 < p ∧ p < 357 + OMA.S_oeis_a090680.A033677 357 :=
  ⟨359, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 357 :=
      A033677_gt_sq (n := 357) (g := 2) (by norm_num)
    omega⟩

lemma tbl_358 : ∃ p : ℕ, p.Prime ∧ 358 < p ∧ p < 358 + OMA.S_oeis_a090680.A033677 358 :=
  ⟨359, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 358 :=
      A033677_gt_sq (n := 358) (g := 1) (by norm_num)
    omega⟩

lemma tbl_359 : ∃ p : ℕ, p.Prime ∧ 359 < p ∧ p < 359 + OMA.S_oeis_a090680.A033677 359 :=
  ⟨367, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 359 :=
      A033677_gt_sq (n := 359) (g := 8) (by norm_num)
    omega⟩

lemma tbl_360 : ∃ p : ℕ, p.Prime ∧ 360 < p ∧ p < 360 + OMA.S_oeis_a090680.A033677 360 :=
  ⟨367, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 360 :=
      A033677_gt_sq (n := 360) (g := 7) (by norm_num)
    omega⟩

lemma tbl_361 : ∃ p : ℕ, p.Prime ∧ 361 < p ∧ p < 361 + OMA.S_oeis_a090680.A033677 361 :=
  ⟨367, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 361 :=
      A033677_gt_sq (n := 361) (g := 6) (by norm_num)
    omega⟩

lemma tbl_362 : ∃ p : ℕ, p.Prime ∧ 362 < p ∧ p < 362 + OMA.S_oeis_a090680.A033677 362 :=
  ⟨367, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 362 :=
      A033677_gt_sq (n := 362) (g := 5) (by norm_num)
    omega⟩

lemma tbl_363 : ∃ p : ℕ, p.Prime ∧ 363 < p ∧ p < 363 + OMA.S_oeis_a090680.A033677 363 :=
  ⟨367, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 363 :=
      A033677_gt_sq (n := 363) (g := 4) (by norm_num)
    omega⟩

lemma tbl_364 : ∃ p : ℕ, p.Prime ∧ 364 < p ∧ p < 364 + OMA.S_oeis_a090680.A033677 364 :=
  ⟨367, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 364 :=
      A033677_gt_sq (n := 364) (g := 3) (by norm_num)
    omega⟩

lemma tbl_365 : ∃ p : ℕ, p.Prime ∧ 365 < p ∧ p < 365 + OMA.S_oeis_a090680.A033677 365 :=
  ⟨367, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 365 :=
      A033677_gt_sq (n := 365) (g := 2) (by norm_num)
    omega⟩

lemma tbl_366 : ∃ p : ℕ, p.Prime ∧ 366 < p ∧ p < 366 + OMA.S_oeis_a090680.A033677 366 :=
  ⟨367, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 366 :=
      A033677_gt_sq (n := 366) (g := 1) (by norm_num)
    omega⟩

lemma tbl_367 : ∃ p : ℕ, p.Prime ∧ 367 < p ∧ p < 367 + OMA.S_oeis_a090680.A033677 367 :=
  ⟨373, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 367 :=
      A033677_gt_sq (n := 367) (g := 6) (by norm_num)
    omega⟩

lemma tbl_368 : ∃ p : ℕ, p.Prime ∧ 368 < p ∧ p < 368 + OMA.S_oeis_a090680.A033677 368 :=
  ⟨373, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 368 :=
      A033677_gt_sq (n := 368) (g := 5) (by norm_num)
    omega⟩

lemma tbl_369 : ∃ p : ℕ, p.Prime ∧ 369 < p ∧ p < 369 + OMA.S_oeis_a090680.A033677 369 :=
  ⟨373, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 369 :=
      A033677_gt_sq (n := 369) (g := 4) (by norm_num)
    omega⟩

lemma tbl_370 : ∃ p : ℕ, p.Prime ∧ 370 < p ∧ p < 370 + OMA.S_oeis_a090680.A033677 370 :=
  ⟨373, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 370 :=
      A033677_gt_sq (n := 370) (g := 3) (by norm_num)
    omega⟩

lemma tbl_371 : ∃ p : ℕ, p.Prime ∧ 371 < p ∧ p < 371 + OMA.S_oeis_a090680.A033677 371 :=
  ⟨373, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 371 :=
      A033677_gt_sq (n := 371) (g := 2) (by norm_num)
    omega⟩

lemma tbl_372 : ∃ p : ℕ, p.Prime ∧ 372 < p ∧ p < 372 + OMA.S_oeis_a090680.A033677 372 :=
  ⟨373, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 372 :=
      A033677_gt_sq (n := 372) (g := 1) (by norm_num)
    omega⟩

lemma tbl_373 : ∃ p : ℕ, p.Prime ∧ 373 < p ∧ p < 373 + OMA.S_oeis_a090680.A033677 373 :=
  ⟨379, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 373 :=
      A033677_gt_sq (n := 373) (g := 6) (by norm_num)
    omega⟩

lemma tbl_374 : ∃ p : ℕ, p.Prime ∧ 374 < p ∧ p < 374 + OMA.S_oeis_a090680.A033677 374 :=
  ⟨379, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 374 :=
      A033677_gt_sq (n := 374) (g := 5) (by norm_num)
    omega⟩

lemma tbl_375 : ∃ p : ℕ, p.Prime ∧ 375 < p ∧ p < 375 + OMA.S_oeis_a090680.A033677 375 :=
  ⟨379, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 375 :=
      A033677_gt_sq (n := 375) (g := 4) (by norm_num)
    omega⟩

lemma tbl_376 : ∃ p : ℕ, p.Prime ∧ 376 < p ∧ p < 376 + OMA.S_oeis_a090680.A033677 376 :=
  ⟨379, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 376 :=
      A033677_gt_sq (n := 376) (g := 3) (by norm_num)
    omega⟩

lemma tbl_377 : ∃ p : ℕ, p.Prime ∧ 377 < p ∧ p < 377 + OMA.S_oeis_a090680.A033677 377 :=
  ⟨379, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 377 :=
      A033677_gt_sq (n := 377) (g := 2) (by norm_num)
    omega⟩

lemma tbl_378 : ∃ p : ℕ, p.Prime ∧ 378 < p ∧ p < 378 + OMA.S_oeis_a090680.A033677 378 :=
  ⟨379, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 378 :=
      A033677_gt_sq (n := 378) (g := 1) (by norm_num)
    omega⟩

lemma tbl_379 : ∃ p : ℕ, p.Prime ∧ 379 < p ∧ p < 379 + OMA.S_oeis_a090680.A033677 379 :=
  ⟨383, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 379 :=
      A033677_gt_sq (n := 379) (g := 4) (by norm_num)
    omega⟩

lemma tbl_380 : ∃ p : ℕ, p.Prime ∧ 380 < p ∧ p < 380 + OMA.S_oeis_a090680.A033677 380 :=
  ⟨383, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 380 :=
      A033677_gt_sq (n := 380) (g := 3) (by norm_num)
    omega⟩

lemma tbl_381 : ∃ p : ℕ, p.Prime ∧ 381 < p ∧ p < 381 + OMA.S_oeis_a090680.A033677 381 :=
  ⟨383, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 381 :=
      A033677_gt_sq (n := 381) (g := 2) (by norm_num)
    omega⟩

lemma tbl_382 : ∃ p : ℕ, p.Prime ∧ 382 < p ∧ p < 382 + OMA.S_oeis_a090680.A033677 382 :=
  ⟨383, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 382 :=
      A033677_gt_sq (n := 382) (g := 1) (by norm_num)
    omega⟩

lemma tbl_383 : ∃ p : ℕ, p.Prime ∧ 383 < p ∧ p < 383 + OMA.S_oeis_a090680.A033677 383 :=
  ⟨389, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 383 :=
      A033677_gt_sq (n := 383) (g := 6) (by norm_num)
    omega⟩

lemma tbl_384 : ∃ p : ℕ, p.Prime ∧ 384 < p ∧ p < 384 + OMA.S_oeis_a090680.A033677 384 :=
  ⟨389, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 384 :=
      A033677_gt_sq (n := 384) (g := 5) (by norm_num)
    omega⟩

lemma tbl_385 : ∃ p : ℕ, p.Prime ∧ 385 < p ∧ p < 385 + OMA.S_oeis_a090680.A033677 385 :=
  ⟨389, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 385 :=
      A033677_gt_sq (n := 385) (g := 4) (by norm_num)
    omega⟩

lemma tbl_386 : ∃ p : ℕ, p.Prime ∧ 386 < p ∧ p < 386 + OMA.S_oeis_a090680.A033677 386 :=
  ⟨389, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 386 :=
      A033677_gt_sq (n := 386) (g := 3) (by norm_num)
    omega⟩

lemma tbl_387 : ∃ p : ℕ, p.Prime ∧ 387 < p ∧ p < 387 + OMA.S_oeis_a090680.A033677 387 :=
  ⟨389, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 387 :=
      A033677_gt_sq (n := 387) (g := 2) (by norm_num)
    omega⟩

lemma tbl_388 : ∃ p : ℕ, p.Prime ∧ 388 < p ∧ p < 388 + OMA.S_oeis_a090680.A033677 388 :=
  ⟨389, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 388 :=
      A033677_gt_sq (n := 388) (g := 1) (by norm_num)
    omega⟩

lemma tbl_389 : ∃ p : ℕ, p.Prime ∧ 389 < p ∧ p < 389 + OMA.S_oeis_a090680.A033677 389 :=
  ⟨397, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 389 :=
      A033677_gt_sq (n := 389) (g := 8) (by norm_num)
    omega⟩

lemma tbl_390 : ∃ p : ℕ, p.Prime ∧ 390 < p ∧ p < 390 + OMA.S_oeis_a090680.A033677 390 :=
  ⟨397, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 390 :=
      A033677_gt_sq (n := 390) (g := 7) (by norm_num)
    omega⟩

lemma tbl_391 : ∃ p : ℕ, p.Prime ∧ 391 < p ∧ p < 391 + OMA.S_oeis_a090680.A033677 391 :=
  ⟨397, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 391 :=
      A033677_gt_sq (n := 391) (g := 6) (by norm_num)
    omega⟩

lemma tbl_392 : ∃ p : ℕ, p.Prime ∧ 392 < p ∧ p < 392 + OMA.S_oeis_a090680.A033677 392 :=
  ⟨397, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 392 :=
      A033677_gt_sq (n := 392) (g := 5) (by norm_num)
    omega⟩

lemma tbl_393 : ∃ p : ℕ, p.Prime ∧ 393 < p ∧ p < 393 + OMA.S_oeis_a090680.A033677 393 :=
  ⟨397, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 393 :=
      A033677_gt_sq (n := 393) (g := 4) (by norm_num)
    omega⟩

lemma tbl_394 : ∃ p : ℕ, p.Prime ∧ 394 < p ∧ p < 394 + OMA.S_oeis_a090680.A033677 394 :=
  ⟨397, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 394 :=
      A033677_gt_sq (n := 394) (g := 3) (by norm_num)
    omega⟩

lemma tbl_395 : ∃ p : ℕ, p.Prime ∧ 395 < p ∧ p < 395 + OMA.S_oeis_a090680.A033677 395 :=
  ⟨397, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 395 :=
      A033677_gt_sq (n := 395) (g := 2) (by norm_num)
    omega⟩

lemma tbl_396 : ∃ p : ℕ, p.Prime ∧ 396 < p ∧ p < 396 + OMA.S_oeis_a090680.A033677 396 :=
  ⟨397, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 396 :=
      A033677_gt_sq (n := 396) (g := 1) (by norm_num)
    omega⟩

lemma tbl_397 : ∃ p : ℕ, p.Prime ∧ 397 < p ∧ p < 397 + OMA.S_oeis_a090680.A033677 397 :=
  ⟨401, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 397 :=
      A033677_gt_sq (n := 397) (g := 4) (by norm_num)
    omega⟩

lemma tbl_398 : ∃ p : ℕ, p.Prime ∧ 398 < p ∧ p < 398 + OMA.S_oeis_a090680.A033677 398 :=
  ⟨401, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 398 :=
      A033677_gt_sq (n := 398) (g := 3) (by norm_num)
    omega⟩

lemma tbl_399 : ∃ p : ℕ, p.Prime ∧ 399 < p ∧ p < 399 + OMA.S_oeis_a090680.A033677 399 :=
  ⟨401, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 399 :=
      A033677_gt_sq (n := 399) (g := 2) (by norm_num)
    omega⟩

lemma tbl_400 : ∃ p : ℕ, p.Prime ∧ 400 < p ∧ p < 400 + OMA.S_oeis_a090680.A033677 400 :=
  ⟨401, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 400 :=
      A033677_gt_sq (n := 400) (g := 1) (by norm_num)
    omega⟩

lemma tbl_401 : ∃ p : ℕ, p.Prime ∧ 401 < p ∧ p < 401 + OMA.S_oeis_a090680.A033677 401 :=
  ⟨409, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 401 :=
      A033677_gt_sq (n := 401) (g := 8) (by norm_num)
    omega⟩

lemma tbl_402 : ∃ p : ℕ, p.Prime ∧ 402 < p ∧ p < 402 + OMA.S_oeis_a090680.A033677 402 :=
  ⟨409, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 402 :=
      A033677_gt_sq (n := 402) (g := 7) (by norm_num)
    omega⟩

lemma tbl_403 : ∃ p : ℕ, p.Prime ∧ 403 < p ∧ p < 403 + OMA.S_oeis_a090680.A033677 403 :=
  ⟨409, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 403 :=
      A033677_gt_sq (n := 403) (g := 6) (by norm_num)
    omega⟩

lemma tbl_404 : ∃ p : ℕ, p.Prime ∧ 404 < p ∧ p < 404 + OMA.S_oeis_a090680.A033677 404 :=
  ⟨409, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 404 :=
      A033677_gt_sq (n := 404) (g := 5) (by norm_num)
    omega⟩

lemma tbl_405 : ∃ p : ℕ, p.Prime ∧ 405 < p ∧ p < 405 + OMA.S_oeis_a090680.A033677 405 :=
  ⟨409, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 405 :=
      A033677_gt_sq (n := 405) (g := 4) (by norm_num)
    omega⟩

lemma tbl_406 : ∃ p : ℕ, p.Prime ∧ 406 < p ∧ p < 406 + OMA.S_oeis_a090680.A033677 406 :=
  ⟨409, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 406 :=
      A033677_gt_sq (n := 406) (g := 3) (by norm_num)
    omega⟩

lemma tbl_407 : ∃ p : ℕ, p.Prime ∧ 407 < p ∧ p < 407 + OMA.S_oeis_a090680.A033677 407 :=
  ⟨409, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 407 :=
      A033677_gt_sq (n := 407) (g := 2) (by norm_num)
    omega⟩

lemma tbl_408 : ∃ p : ℕ, p.Prime ∧ 408 < p ∧ p < 408 + OMA.S_oeis_a090680.A033677 408 :=
  ⟨409, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 408 :=
      A033677_gt_sq (n := 408) (g := 1) (by norm_num)
    omega⟩

lemma tbl_409 : ∃ p : ℕ, p.Prime ∧ 409 < p ∧ p < 409 + OMA.S_oeis_a090680.A033677 409 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 409 :=
      A033677_gt_sq (n := 409) (g := 10) (by norm_num)
    omega⟩

lemma tbl_410 : ∃ p : ℕ, p.Prime ∧ 410 < p ∧ p < 410 + OMA.S_oeis_a090680.A033677 410 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 410 :=
      A033677_gt_sq (n := 410) (g := 9) (by norm_num)
    omega⟩

lemma tbl_411 : ∃ p : ℕ, p.Prime ∧ 411 < p ∧ p < 411 + OMA.S_oeis_a090680.A033677 411 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 411 :=
      A033677_gt_sq (n := 411) (g := 8) (by norm_num)
    omega⟩

lemma tbl_412 : ∃ p : ℕ, p.Prime ∧ 412 < p ∧ p < 412 + OMA.S_oeis_a090680.A033677 412 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 412 :=
      A033677_gt_sq (n := 412) (g := 7) (by norm_num)
    omega⟩

lemma tbl_413 : ∃ p : ℕ, p.Prime ∧ 413 < p ∧ p < 413 + OMA.S_oeis_a090680.A033677 413 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 413 :=
      A033677_gt_sq (n := 413) (g := 6) (by norm_num)
    omega⟩

lemma tbl_414 : ∃ p : ℕ, p.Prime ∧ 414 < p ∧ p < 414 + OMA.S_oeis_a090680.A033677 414 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 414 :=
      A033677_gt_sq (n := 414) (g := 5) (by norm_num)
    omega⟩

lemma tbl_415 : ∃ p : ℕ, p.Prime ∧ 415 < p ∧ p < 415 + OMA.S_oeis_a090680.A033677 415 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 415 :=
      A033677_gt_sq (n := 415) (g := 4) (by norm_num)
    omega⟩

lemma tbl_416 : ∃ p : ℕ, p.Prime ∧ 416 < p ∧ p < 416 + OMA.S_oeis_a090680.A033677 416 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 416 :=
      A033677_gt_sq (n := 416) (g := 3) (by norm_num)
    omega⟩

lemma tbl_417 : ∃ p : ℕ, p.Prime ∧ 417 < p ∧ p < 417 + OMA.S_oeis_a090680.A033677 417 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 417 :=
      A033677_gt_sq (n := 417) (g := 2) (by norm_num)
    omega⟩

lemma tbl_418 : ∃ p : ℕ, p.Prime ∧ 418 < p ∧ p < 418 + OMA.S_oeis_a090680.A033677 418 :=
  ⟨419, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 418 :=
      A033677_gt_sq (n := 418) (g := 1) (by norm_num)
    omega⟩

lemma tbl_419 : ∃ p : ℕ, p.Prime ∧ 419 < p ∧ p < 419 + OMA.S_oeis_a090680.A033677 419 :=
  ⟨421, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 419 :=
      A033677_gt_sq (n := 419) (g := 2) (by norm_num)
    omega⟩

lemma tbl_420 : ∃ p : ℕ, p.Prime ∧ 420 < p ∧ p < 420 + OMA.S_oeis_a090680.A033677 420 :=
  ⟨421, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 420 :=
      A033677_gt_sq (n := 420) (g := 1) (by norm_num)
    omega⟩

lemma tbl_421 : ∃ p : ℕ, p.Prime ∧ 421 < p ∧ p < 421 + OMA.S_oeis_a090680.A033677 421 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 421 :=
      A033677_gt_sq (n := 421) (g := 10) (by norm_num)
    omega⟩

lemma tbl_422 : ∃ p : ℕ, p.Prime ∧ 422 < p ∧ p < 422 + OMA.S_oeis_a090680.A033677 422 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 422 :=
      A033677_gt_sq (n := 422) (g := 9) (by norm_num)
    omega⟩

lemma tbl_423 : ∃ p : ℕ, p.Prime ∧ 423 < p ∧ p < 423 + OMA.S_oeis_a090680.A033677 423 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 423 :=
      A033677_gt_sq (n := 423) (g := 8) (by norm_num)
    omega⟩

lemma tbl_424 : ∃ p : ℕ, p.Prime ∧ 424 < p ∧ p < 424 + OMA.S_oeis_a090680.A033677 424 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 424 :=
      A033677_gt_sq (n := 424) (g := 7) (by norm_num)
    omega⟩

lemma tbl_425 : ∃ p : ℕ, p.Prime ∧ 425 < p ∧ p < 425 + OMA.S_oeis_a090680.A033677 425 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 425 :=
      A033677_gt_sq (n := 425) (g := 6) (by norm_num)
    omega⟩

lemma tbl_426 : ∃ p : ℕ, p.Prime ∧ 426 < p ∧ p < 426 + OMA.S_oeis_a090680.A033677 426 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 426 :=
      A033677_gt_sq (n := 426) (g := 5) (by norm_num)
    omega⟩

lemma tbl_427 : ∃ p : ℕ, p.Prime ∧ 427 < p ∧ p < 427 + OMA.S_oeis_a090680.A033677 427 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 427 :=
      A033677_gt_sq (n := 427) (g := 4) (by norm_num)
    omega⟩

lemma tbl_428 : ∃ p : ℕ, p.Prime ∧ 428 < p ∧ p < 428 + OMA.S_oeis_a090680.A033677 428 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 428 :=
      A033677_gt_sq (n := 428) (g := 3) (by norm_num)
    omega⟩

lemma tbl_429 : ∃ p : ℕ, p.Prime ∧ 429 < p ∧ p < 429 + OMA.S_oeis_a090680.A033677 429 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 429 :=
      A033677_gt_sq (n := 429) (g := 2) (by norm_num)
    omega⟩

lemma tbl_430 : ∃ p : ℕ, p.Prime ∧ 430 < p ∧ p < 430 + OMA.S_oeis_a090680.A033677 430 :=
  ⟨431, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 430 :=
      A033677_gt_sq (n := 430) (g := 1) (by norm_num)
    omega⟩

lemma tbl_431 : ∃ p : ℕ, p.Prime ∧ 431 < p ∧ p < 431 + OMA.S_oeis_a090680.A033677 431 :=
  ⟨433, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 431 :=
      A033677_gt_sq (n := 431) (g := 2) (by norm_num)
    omega⟩

lemma tbl_432 : ∃ p : ℕ, p.Prime ∧ 432 < p ∧ p < 432 + OMA.S_oeis_a090680.A033677 432 :=
  ⟨433, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 432 :=
      A033677_gt_sq (n := 432) (g := 1) (by norm_num)
    omega⟩

lemma tbl_433 : ∃ p : ℕ, p.Prime ∧ 433 < p ∧ p < 433 + OMA.S_oeis_a090680.A033677 433 :=
  ⟨439, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 433 :=
      A033677_gt_sq (n := 433) (g := 6) (by norm_num)
    omega⟩

lemma tbl_434 : ∃ p : ℕ, p.Prime ∧ 434 < p ∧ p < 434 + OMA.S_oeis_a090680.A033677 434 :=
  ⟨439, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 434 :=
      A033677_gt_sq (n := 434) (g := 5) (by norm_num)
    omega⟩

lemma tbl_435 : ∃ p : ℕ, p.Prime ∧ 435 < p ∧ p < 435 + OMA.S_oeis_a090680.A033677 435 :=
  ⟨439, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 435 :=
      A033677_gt_sq (n := 435) (g := 4) (by norm_num)
    omega⟩

lemma tbl_436 : ∃ p : ℕ, p.Prime ∧ 436 < p ∧ p < 436 + OMA.S_oeis_a090680.A033677 436 :=
  ⟨439, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 436 :=
      A033677_gt_sq (n := 436) (g := 3) (by norm_num)
    omega⟩

lemma tbl_437 : ∃ p : ℕ, p.Prime ∧ 437 < p ∧ p < 437 + OMA.S_oeis_a090680.A033677 437 :=
  ⟨439, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 437 :=
      A033677_gt_sq (n := 437) (g := 2) (by norm_num)
    omega⟩

lemma tbl_438 : ∃ p : ℕ, p.Prime ∧ 438 < p ∧ p < 438 + OMA.S_oeis_a090680.A033677 438 :=
  ⟨439, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 438 :=
      A033677_gt_sq (n := 438) (g := 1) (by norm_num)
    omega⟩

lemma tbl_439 : ∃ p : ℕ, p.Prime ∧ 439 < p ∧ p < 439 + OMA.S_oeis_a090680.A033677 439 :=
  ⟨443, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 439 :=
      A033677_gt_sq (n := 439) (g := 4) (by norm_num)
    omega⟩

lemma tbl_440 : ∃ p : ℕ, p.Prime ∧ 440 < p ∧ p < 440 + OMA.S_oeis_a090680.A033677 440 :=
  ⟨443, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 440 :=
      A033677_gt_sq (n := 440) (g := 3) (by norm_num)
    omega⟩

lemma tbl_441 : ∃ p : ℕ, p.Prime ∧ 441 < p ∧ p < 441 + OMA.S_oeis_a090680.A033677 441 :=
  ⟨443, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 441 :=
      A033677_gt_sq (n := 441) (g := 2) (by norm_num)
    omega⟩

lemma tbl_442 : ∃ p : ℕ, p.Prime ∧ 442 < p ∧ p < 442 + OMA.S_oeis_a090680.A033677 442 :=
  ⟨443, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 442 :=
      A033677_gt_sq (n := 442) (g := 1) (by norm_num)
    omega⟩

lemma tbl_443 : ∃ p : ℕ, p.Prime ∧ 443 < p ∧ p < 443 + OMA.S_oeis_a090680.A033677 443 :=
  ⟨449, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 443 :=
      A033677_gt_sq (n := 443) (g := 6) (by norm_num)
    omega⟩

lemma tbl_444 : ∃ p : ℕ, p.Prime ∧ 444 < p ∧ p < 444 + OMA.S_oeis_a090680.A033677 444 :=
  ⟨449, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 444 :=
      A033677_gt_sq (n := 444) (g := 5) (by norm_num)
    omega⟩

lemma tbl_445 : ∃ p : ℕ, p.Prime ∧ 445 < p ∧ p < 445 + OMA.S_oeis_a090680.A033677 445 :=
  ⟨449, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 445 :=
      A033677_gt_sq (n := 445) (g := 4) (by norm_num)
    omega⟩

lemma tbl_446 : ∃ p : ℕ, p.Prime ∧ 446 < p ∧ p < 446 + OMA.S_oeis_a090680.A033677 446 :=
  ⟨449, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 446 :=
      A033677_gt_sq (n := 446) (g := 3) (by norm_num)
    omega⟩

lemma tbl_447 : ∃ p : ℕ, p.Prime ∧ 447 < p ∧ p < 447 + OMA.S_oeis_a090680.A033677 447 :=
  ⟨449, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 447 :=
      A033677_gt_sq (n := 447) (g := 2) (by norm_num)
    omega⟩

lemma tbl_448 : ∃ p : ℕ, p.Prime ∧ 448 < p ∧ p < 448 + OMA.S_oeis_a090680.A033677 448 :=
  ⟨449, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 448 :=
      A033677_gt_sq (n := 448) (g := 1) (by norm_num)
    omega⟩

lemma tbl_449 : ∃ p : ℕ, p.Prime ∧ 449 < p ∧ p < 449 + OMA.S_oeis_a090680.A033677 449 :=
  ⟨457, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 449 :=
      A033677_gt_sq (n := 449) (g := 8) (by norm_num)
    omega⟩

lemma tbl_450 : ∃ p : ℕ, p.Prime ∧ 450 < p ∧ p < 450 + OMA.S_oeis_a090680.A033677 450 :=
  ⟨457, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 450 :=
      A033677_gt_sq (n := 450) (g := 7) (by norm_num)
    omega⟩

lemma tbl_451 : ∃ p : ℕ, p.Prime ∧ 451 < p ∧ p < 451 + OMA.S_oeis_a090680.A033677 451 :=
  ⟨457, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 451 :=
      A033677_gt_sq (n := 451) (g := 6) (by norm_num)
    omega⟩

lemma tbl_452 : ∃ p : ℕ, p.Prime ∧ 452 < p ∧ p < 452 + OMA.S_oeis_a090680.A033677 452 :=
  ⟨457, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 452 :=
      A033677_gt_sq (n := 452) (g := 5) (by norm_num)
    omega⟩

lemma tbl_453 : ∃ p : ℕ, p.Prime ∧ 453 < p ∧ p < 453 + OMA.S_oeis_a090680.A033677 453 :=
  ⟨457, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 453 :=
      A033677_gt_sq (n := 453) (g := 4) (by norm_num)
    omega⟩

lemma tbl_454 : ∃ p : ℕ, p.Prime ∧ 454 < p ∧ p < 454 + OMA.S_oeis_a090680.A033677 454 :=
  ⟨457, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 454 :=
      A033677_gt_sq (n := 454) (g := 3) (by norm_num)
    omega⟩

lemma tbl_455 : ∃ p : ℕ, p.Prime ∧ 455 < p ∧ p < 455 + OMA.S_oeis_a090680.A033677 455 :=
  ⟨457, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 455 :=
      A033677_gt_sq (n := 455) (g := 2) (by norm_num)
    omega⟩

lemma tbl_456 : ∃ p : ℕ, p.Prime ∧ 456 < p ∧ p < 456 + OMA.S_oeis_a090680.A033677 456 :=
  ⟨457, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 456 :=
      A033677_gt_sq (n := 456) (g := 1) (by norm_num)
    omega⟩

lemma tbl_457 : ∃ p : ℕ, p.Prime ∧ 457 < p ∧ p < 457 + OMA.S_oeis_a090680.A033677 457 :=
  ⟨461, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 457 :=
      A033677_gt_sq (n := 457) (g := 4) (by norm_num)
    omega⟩

lemma tbl_458 : ∃ p : ℕ, p.Prime ∧ 458 < p ∧ p < 458 + OMA.S_oeis_a090680.A033677 458 :=
  ⟨461, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 458 :=
      A033677_gt_sq (n := 458) (g := 3) (by norm_num)
    omega⟩

lemma tbl_459 : ∃ p : ℕ, p.Prime ∧ 459 < p ∧ p < 459 + OMA.S_oeis_a090680.A033677 459 :=
  ⟨461, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 459 :=
      A033677_gt_sq (n := 459) (g := 2) (by norm_num)
    omega⟩

lemma tbl_460 : ∃ p : ℕ, p.Prime ∧ 460 < p ∧ p < 460 + OMA.S_oeis_a090680.A033677 460 :=
  ⟨461, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 460 :=
      A033677_gt_sq (n := 460) (g := 1) (by norm_num)
    omega⟩

lemma tbl_461 : ∃ p : ℕ, p.Prime ∧ 461 < p ∧ p < 461 + OMA.S_oeis_a090680.A033677 461 :=
  ⟨463, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 461 :=
      A033677_gt_sq (n := 461) (g := 2) (by norm_num)
    omega⟩

lemma tbl_462 : ∃ p : ℕ, p.Prime ∧ 462 < p ∧ p < 462 + OMA.S_oeis_a090680.A033677 462 :=
  ⟨463, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 462 :=
      A033677_gt_sq (n := 462) (g := 1) (by norm_num)
    omega⟩

lemma tbl_463 : ∃ p : ℕ, p.Prime ∧ 463 < p ∧ p < 463 + OMA.S_oeis_a090680.A033677 463 :=
  ⟨467, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 463 :=
      A033677_gt_sq (n := 463) (g := 4) (by norm_num)
    omega⟩

lemma tbl_464 : ∃ p : ℕ, p.Prime ∧ 464 < p ∧ p < 464 + OMA.S_oeis_a090680.A033677 464 :=
  ⟨467, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 464 :=
      A033677_gt_sq (n := 464) (g := 3) (by norm_num)
    omega⟩

lemma tbl_465 : ∃ p : ℕ, p.Prime ∧ 465 < p ∧ p < 465 + OMA.S_oeis_a090680.A033677 465 :=
  ⟨467, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 465 :=
      A033677_gt_sq (n := 465) (g := 2) (by norm_num)
    omega⟩

lemma tbl_466 : ∃ p : ℕ, p.Prime ∧ 466 < p ∧ p < 466 + OMA.S_oeis_a090680.A033677 466 :=
  ⟨467, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 466 :=
      A033677_gt_sq (n := 466) (g := 1) (by norm_num)
    omega⟩

lemma tbl_467 : ∃ p : ℕ, p.Prime ∧ 467 < p ∧ p < 467 + OMA.S_oeis_a090680.A033677 467 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 467 :=
      A033677_gt_sq (n := 467) (g := 12) (by norm_num)
    omega⟩

lemma tbl_468 : ∃ p : ℕ, p.Prime ∧ 468 < p ∧ p < 468 + OMA.S_oeis_a090680.A033677 468 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 468 :=
      A033677_gt_sq (n := 468) (g := 11) (by norm_num)
    omega⟩

lemma tbl_469 : ∃ p : ℕ, p.Prime ∧ 469 < p ∧ p < 469 + OMA.S_oeis_a090680.A033677 469 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 469 :=
      A033677_gt_sq (n := 469) (g := 10) (by norm_num)
    omega⟩

lemma tbl_470 : ∃ p : ℕ, p.Prime ∧ 470 < p ∧ p < 470 + OMA.S_oeis_a090680.A033677 470 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 470 :=
      A033677_gt_sq (n := 470) (g := 9) (by norm_num)
    omega⟩

lemma tbl_471 : ∃ p : ℕ, p.Prime ∧ 471 < p ∧ p < 471 + OMA.S_oeis_a090680.A033677 471 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 471 :=
      A033677_gt_sq (n := 471) (g := 8) (by norm_num)
    omega⟩

lemma tbl_472 : ∃ p : ℕ, p.Prime ∧ 472 < p ∧ p < 472 + OMA.S_oeis_a090680.A033677 472 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 472 :=
      A033677_gt_sq (n := 472) (g := 7) (by norm_num)
    omega⟩

lemma tbl_473 : ∃ p : ℕ, p.Prime ∧ 473 < p ∧ p < 473 + OMA.S_oeis_a090680.A033677 473 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 473 :=
      A033677_gt_sq (n := 473) (g := 6) (by norm_num)
    omega⟩

lemma tbl_474 : ∃ p : ℕ, p.Prime ∧ 474 < p ∧ p < 474 + OMA.S_oeis_a090680.A033677 474 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 474 :=
      A033677_gt_sq (n := 474) (g := 5) (by norm_num)
    omega⟩

lemma tbl_475 : ∃ p : ℕ, p.Prime ∧ 475 < p ∧ p < 475 + OMA.S_oeis_a090680.A033677 475 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 475 :=
      A033677_gt_sq (n := 475) (g := 4) (by norm_num)
    omega⟩

lemma tbl_476 : ∃ p : ℕ, p.Prime ∧ 476 < p ∧ p < 476 + OMA.S_oeis_a090680.A033677 476 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 476 :=
      A033677_gt_sq (n := 476) (g := 3) (by norm_num)
    omega⟩

lemma tbl_477 : ∃ p : ℕ, p.Prime ∧ 477 < p ∧ p < 477 + OMA.S_oeis_a090680.A033677 477 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 477 :=
      A033677_gt_sq (n := 477) (g := 2) (by norm_num)
    omega⟩

lemma tbl_478 : ∃ p : ℕ, p.Prime ∧ 478 < p ∧ p < 478 + OMA.S_oeis_a090680.A033677 478 :=
  ⟨479, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 478 :=
      A033677_gt_sq (n := 478) (g := 1) (by norm_num)
    omega⟩

lemma tbl_479 : ∃ p : ℕ, p.Prime ∧ 479 < p ∧ p < 479 + OMA.S_oeis_a090680.A033677 479 :=
  ⟨487, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 479 :=
      A033677_gt_sq (n := 479) (g := 8) (by norm_num)
    omega⟩

lemma tbl_480 : ∃ p : ℕ, p.Prime ∧ 480 < p ∧ p < 480 + OMA.S_oeis_a090680.A033677 480 :=
  ⟨487, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 480 :=
      A033677_gt_sq (n := 480) (g := 7) (by norm_num)
    omega⟩

lemma tbl_481 : ∃ p : ℕ, p.Prime ∧ 481 < p ∧ p < 481 + OMA.S_oeis_a090680.A033677 481 :=
  ⟨487, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 481 :=
      A033677_gt_sq (n := 481) (g := 6) (by norm_num)
    omega⟩

lemma tbl_482 : ∃ p : ℕ, p.Prime ∧ 482 < p ∧ p < 482 + OMA.S_oeis_a090680.A033677 482 :=
  ⟨487, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 482 :=
      A033677_gt_sq (n := 482) (g := 5) (by norm_num)
    omega⟩

lemma tbl_483 : ∃ p : ℕ, p.Prime ∧ 483 < p ∧ p < 483 + OMA.S_oeis_a090680.A033677 483 :=
  ⟨487, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 483 :=
      A033677_gt_sq (n := 483) (g := 4) (by norm_num)
    omega⟩

lemma tbl_484 : ∃ p : ℕ, p.Prime ∧ 484 < p ∧ p < 484 + OMA.S_oeis_a090680.A033677 484 :=
  ⟨487, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 484 :=
      A033677_gt_sq (n := 484) (g := 3) (by norm_num)
    omega⟩

lemma tbl_485 : ∃ p : ℕ, p.Prime ∧ 485 < p ∧ p < 485 + OMA.S_oeis_a090680.A033677 485 :=
  ⟨487, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 485 :=
      A033677_gt_sq (n := 485) (g := 2) (by norm_num)
    omega⟩

lemma tbl_486 : ∃ p : ℕ, p.Prime ∧ 486 < p ∧ p < 486 + OMA.S_oeis_a090680.A033677 486 :=
  ⟨487, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 486 :=
      A033677_gt_sq (n := 486) (g := 1) (by norm_num)
    omega⟩

lemma tbl_487 : ∃ p : ℕ, p.Prime ∧ 487 < p ∧ p < 487 + OMA.S_oeis_a090680.A033677 487 :=
  ⟨491, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 487 :=
      A033677_gt_sq (n := 487) (g := 4) (by norm_num)
    omega⟩

lemma tbl_488 : ∃ p : ℕ, p.Prime ∧ 488 < p ∧ p < 488 + OMA.S_oeis_a090680.A033677 488 :=
  ⟨491, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 488 :=
      A033677_gt_sq (n := 488) (g := 3) (by norm_num)
    omega⟩

lemma tbl_489 : ∃ p : ℕ, p.Prime ∧ 489 < p ∧ p < 489 + OMA.S_oeis_a090680.A033677 489 :=
  ⟨491, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 489 :=
      A033677_gt_sq (n := 489) (g := 2) (by norm_num)
    omega⟩

lemma tbl_490 : ∃ p : ℕ, p.Prime ∧ 490 < p ∧ p < 490 + OMA.S_oeis_a090680.A033677 490 :=
  ⟨491, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 490 :=
      A033677_gt_sq (n := 490) (g := 1) (by norm_num)
    omega⟩

lemma tbl_491 : ∃ p : ℕ, p.Prime ∧ 491 < p ∧ p < 491 + OMA.S_oeis_a090680.A033677 491 :=
  ⟨499, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 491 :=
      A033677_gt_sq (n := 491) (g := 8) (by norm_num)
    omega⟩

lemma tbl_492 : ∃ p : ℕ, p.Prime ∧ 492 < p ∧ p < 492 + OMA.S_oeis_a090680.A033677 492 :=
  ⟨499, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 492 :=
      A033677_gt_sq (n := 492) (g := 7) (by norm_num)
    omega⟩

lemma tbl_493 : ∃ p : ℕ, p.Prime ∧ 493 < p ∧ p < 493 + OMA.S_oeis_a090680.A033677 493 :=
  ⟨499, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 493 :=
      A033677_gt_sq (n := 493) (g := 6) (by norm_num)
    omega⟩

lemma tbl_494 : ∃ p : ℕ, p.Prime ∧ 494 < p ∧ p < 494 + OMA.S_oeis_a090680.A033677 494 :=
  ⟨499, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 494 :=
      A033677_gt_sq (n := 494) (g := 5) (by norm_num)
    omega⟩

lemma tbl_495 : ∃ p : ℕ, p.Prime ∧ 495 < p ∧ p < 495 + OMA.S_oeis_a090680.A033677 495 :=
  ⟨499, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 495 :=
      A033677_gt_sq (n := 495) (g := 4) (by norm_num)
    omega⟩

lemma tbl_496 : ∃ p : ℕ, p.Prime ∧ 496 < p ∧ p < 496 + OMA.S_oeis_a090680.A033677 496 :=
  ⟨499, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 496 :=
      A033677_gt_sq (n := 496) (g := 3) (by norm_num)
    omega⟩

lemma tbl_497 : ∃ p : ℕ, p.Prime ∧ 497 < p ∧ p < 497 + OMA.S_oeis_a090680.A033677 497 :=
  ⟨499, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 497 :=
      A033677_gt_sq (n := 497) (g := 2) (by norm_num)
    omega⟩

lemma tbl_498 : ∃ p : ℕ, p.Prime ∧ 498 < p ∧ p < 498 + OMA.S_oeis_a090680.A033677 498 :=
  ⟨499, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 498 :=
      A033677_gt_sq (n := 498) (g := 1) (by norm_num)
    omega⟩

lemma tbl_499 : ∃ p : ℕ, p.Prime ∧ 499 < p ∧ p < 499 + OMA.S_oeis_a090680.A033677 499 :=
  ⟨503, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 499 :=
      A033677_gt_sq (n := 499) (g := 4) (by norm_num)
    omega⟩

lemma tbl_500 : ∃ p : ℕ, p.Prime ∧ 500 < p ∧ p < 500 + OMA.S_oeis_a090680.A033677 500 :=
  ⟨503, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 500 :=
      A033677_gt_sq (n := 500) (g := 3) (by norm_num)
    omega⟩

lemma tbl_501 : ∃ p : ℕ, p.Prime ∧ 501 < p ∧ p < 501 + OMA.S_oeis_a090680.A033677 501 :=
  ⟨503, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 501 :=
      A033677_gt_sq (n := 501) (g := 2) (by norm_num)
    omega⟩

lemma tbl_502 : ∃ p : ℕ, p.Prime ∧ 502 < p ∧ p < 502 + OMA.S_oeis_a090680.A033677 502 :=
  ⟨503, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 502 :=
      A033677_gt_sq (n := 502) (g := 1) (by norm_num)
    omega⟩

lemma tbl_503 : ∃ p : ℕ, p.Prime ∧ 503 < p ∧ p < 503 + OMA.S_oeis_a090680.A033677 503 :=
  ⟨509, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 503 :=
      A033677_gt_sq (n := 503) (g := 6) (by norm_num)
    omega⟩

lemma tbl_504 : ∃ p : ℕ, p.Prime ∧ 504 < p ∧ p < 504 + OMA.S_oeis_a090680.A033677 504 :=
  ⟨509, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 504 :=
      A033677_gt_sq (n := 504) (g := 5) (by norm_num)
    omega⟩

lemma tbl_505 : ∃ p : ℕ, p.Prime ∧ 505 < p ∧ p < 505 + OMA.S_oeis_a090680.A033677 505 :=
  ⟨509, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 505 :=
      A033677_gt_sq (n := 505) (g := 4) (by norm_num)
    omega⟩

lemma tbl_506 : ∃ p : ℕ, p.Prime ∧ 506 < p ∧ p < 506 + OMA.S_oeis_a090680.A033677 506 :=
  ⟨509, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 506 :=
      A033677_gt_sq (n := 506) (g := 3) (by norm_num)
    omega⟩

lemma tbl_507 : ∃ p : ℕ, p.Prime ∧ 507 < p ∧ p < 507 + OMA.S_oeis_a090680.A033677 507 :=
  ⟨509, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 507 :=
      A033677_gt_sq (n := 507) (g := 2) (by norm_num)
    omega⟩

lemma tbl_508 : ∃ p : ℕ, p.Prime ∧ 508 < p ∧ p < 508 + OMA.S_oeis_a090680.A033677 508 :=
  ⟨509, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 508 :=
      A033677_gt_sq (n := 508) (g := 1) (by norm_num)
    omega⟩

lemma tbl_509 : ∃ p : ℕ, p.Prime ∧ 509 < p ∧ p < 509 + OMA.S_oeis_a090680.A033677 509 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 509 :=
      A033677_gt_sq (n := 509) (g := 12) (by norm_num)
    omega⟩

lemma tbl_510 : ∃ p : ℕ, p.Prime ∧ 510 < p ∧ p < 510 + OMA.S_oeis_a090680.A033677 510 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 510 :=
      A033677_gt_sq (n := 510) (g := 11) (by norm_num)
    omega⟩

lemma tbl_511 : ∃ p : ℕ, p.Prime ∧ 511 < p ∧ p < 511 + OMA.S_oeis_a090680.A033677 511 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 511 :=
      A033677_gt_sq (n := 511) (g := 10) (by norm_num)
    omega⟩

lemma tbl_512 : ∃ p : ℕ, p.Prime ∧ 512 < p ∧ p < 512 + OMA.S_oeis_a090680.A033677 512 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 512 :=
      A033677_gt_sq (n := 512) (g := 9) (by norm_num)
    omega⟩

lemma tbl_513 : ∃ p : ℕ, p.Prime ∧ 513 < p ∧ p < 513 + OMA.S_oeis_a090680.A033677 513 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 513 :=
      A033677_gt_sq (n := 513) (g := 8) (by norm_num)
    omega⟩

lemma tbl_514 : ∃ p : ℕ, p.Prime ∧ 514 < p ∧ p < 514 + OMA.S_oeis_a090680.A033677 514 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 514 :=
      A033677_gt_sq (n := 514) (g := 7) (by norm_num)
    omega⟩

lemma tbl_515 : ∃ p : ℕ, p.Prime ∧ 515 < p ∧ p < 515 + OMA.S_oeis_a090680.A033677 515 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 515 :=
      A033677_gt_sq (n := 515) (g := 6) (by norm_num)
    omega⟩

lemma tbl_516 : ∃ p : ℕ, p.Prime ∧ 516 < p ∧ p < 516 + OMA.S_oeis_a090680.A033677 516 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 516 :=
      A033677_gt_sq (n := 516) (g := 5) (by norm_num)
    omega⟩

lemma tbl_517 : ∃ p : ℕ, p.Prime ∧ 517 < p ∧ p < 517 + OMA.S_oeis_a090680.A033677 517 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 517 :=
      A033677_gt_sq (n := 517) (g := 4) (by norm_num)
    omega⟩

lemma tbl_518 : ∃ p : ℕ, p.Prime ∧ 518 < p ∧ p < 518 + OMA.S_oeis_a090680.A033677 518 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 518 :=
      A033677_gt_sq (n := 518) (g := 3) (by norm_num)
    omega⟩

lemma tbl_519 : ∃ p : ℕ, p.Prime ∧ 519 < p ∧ p < 519 + OMA.S_oeis_a090680.A033677 519 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 519 :=
      A033677_gt_sq (n := 519) (g := 2) (by norm_num)
    omega⟩

lemma tbl_520 : ∃ p : ℕ, p.Prime ∧ 520 < p ∧ p < 520 + OMA.S_oeis_a090680.A033677 520 :=
  ⟨521, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 520 :=
      A033677_gt_sq (n := 520) (g := 1) (by norm_num)
    omega⟩

lemma tbl_521 : ∃ p : ℕ, p.Prime ∧ 521 < p ∧ p < 521 + OMA.S_oeis_a090680.A033677 521 :=
  ⟨523, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 521 :=
      A033677_gt_sq (n := 521) (g := 2) (by norm_num)
    omega⟩

lemma tbl_522 : ∃ p : ℕ, p.Prime ∧ 522 < p ∧ p < 522 + OMA.S_oeis_a090680.A033677 522 :=
  ⟨523, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 522 :=
      A033677_gt_sq (n := 522) (g := 1) (by norm_num)
    omega⟩

lemma tbl_523 : ∃ p : ℕ, p.Prime ∧ 523 < p ∧ p < 523 + OMA.S_oeis_a090680.A033677 523 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 18 < OMA.S_oeis_a090680.A033677 523 :=
      A033677_gt_sq (n := 523) (g := 18) (by norm_num)
    omega⟩

lemma tbl_524 : ∃ p : ℕ, p.Prime ∧ 524 < p ∧ p < 524 + OMA.S_oeis_a090680.A033677 524 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 17 < OMA.S_oeis_a090680.A033677 524 :=
      A033677_gt_sq (n := 524) (g := 17) (by norm_num)
    omega⟩

lemma tbl_525 : ∃ p : ℕ, p.Prime ∧ 525 < p ∧ p < 525 + OMA.S_oeis_a090680.A033677 525 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 16 < OMA.S_oeis_a090680.A033677 525 :=
      A033677_gt_sq (n := 525) (g := 16) (by norm_num)
    omega⟩

lemma tbl_526 : ∃ p : ℕ, p.Prime ∧ 526 < p ∧ p < 526 + OMA.S_oeis_a090680.A033677 526 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 15 < OMA.S_oeis_a090680.A033677 526 :=
      A033677_gt_sq (n := 526) (g := 15) (by norm_num)
    omega⟩

lemma tbl_527 : ∃ p : ℕ, p.Prime ∧ 527 < p ∧ p < 527 + OMA.S_oeis_a090680.A033677 527 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 14 < OMA.S_oeis_a090680.A033677 527 :=
      A033677_gt_sq (n := 527) (g := 14) (by norm_num)
    omega⟩

lemma tbl_528 : ∃ p : ℕ, p.Prime ∧ 528 < p ∧ p < 528 + OMA.S_oeis_a090680.A033677 528 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 13 < OMA.S_oeis_a090680.A033677 528 :=
      A033677_gt_sq (n := 528) (g := 13) (by norm_num)
    omega⟩

lemma tbl_529 : ∃ p : ℕ, p.Prime ∧ 529 < p ∧ p < 529 + OMA.S_oeis_a090680.A033677 529 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 529 :=
      A033677_gt_sq (n := 529) (g := 12) (by norm_num)
    omega⟩

lemma tbl_530 : ∃ p : ℕ, p.Prime ∧ 530 < p ∧ p < 530 + OMA.S_oeis_a090680.A033677 530 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 530 :=
      A033677_gt_sq (n := 530) (g := 11) (by norm_num)
    omega⟩

lemma tbl_531 : ∃ p : ℕ, p.Prime ∧ 531 < p ∧ p < 531 + OMA.S_oeis_a090680.A033677 531 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 531 :=
      A033677_gt_sq (n := 531) (g := 10) (by norm_num)
    omega⟩

lemma tbl_532 : ∃ p : ℕ, p.Prime ∧ 532 < p ∧ p < 532 + OMA.S_oeis_a090680.A033677 532 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 532 :=
      A033677_gt_sq (n := 532) (g := 9) (by norm_num)
    omega⟩

lemma tbl_533 : ∃ p : ℕ, p.Prime ∧ 533 < p ∧ p < 533 + OMA.S_oeis_a090680.A033677 533 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 533 :=
      A033677_gt_sq (n := 533) (g := 8) (by norm_num)
    omega⟩

lemma tbl_534 : ∃ p : ℕ, p.Prime ∧ 534 < p ∧ p < 534 + OMA.S_oeis_a090680.A033677 534 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 534 :=
      A033677_gt_sq (n := 534) (g := 7) (by norm_num)
    omega⟩

lemma tbl_535 : ∃ p : ℕ, p.Prime ∧ 535 < p ∧ p < 535 + OMA.S_oeis_a090680.A033677 535 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 535 :=
      A033677_gt_sq (n := 535) (g := 6) (by norm_num)
    omega⟩

lemma tbl_536 : ∃ p : ℕ, p.Prime ∧ 536 < p ∧ p < 536 + OMA.S_oeis_a090680.A033677 536 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 536 :=
      A033677_gt_sq (n := 536) (g := 5) (by norm_num)
    omega⟩

lemma tbl_537 : ∃ p : ℕ, p.Prime ∧ 537 < p ∧ p < 537 + OMA.S_oeis_a090680.A033677 537 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 537 :=
      A033677_gt_sq (n := 537) (g := 4) (by norm_num)
    omega⟩

lemma tbl_538 : ∃ p : ℕ, p.Prime ∧ 538 < p ∧ p < 538 + OMA.S_oeis_a090680.A033677 538 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 538 :=
      A033677_gt_sq (n := 538) (g := 3) (by norm_num)
    omega⟩

lemma tbl_539 : ∃ p : ℕ, p.Prime ∧ 539 < p ∧ p < 539 + OMA.S_oeis_a090680.A033677 539 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 539 :=
      A033677_gt_sq (n := 539) (g := 2) (by norm_num)
    omega⟩

lemma tbl_540 : ∃ p : ℕ, p.Prime ∧ 540 < p ∧ p < 540 + OMA.S_oeis_a090680.A033677 540 :=
  ⟨541, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 540 :=
      A033677_gt_sq (n := 540) (g := 1) (by norm_num)
    omega⟩

lemma tbl_541 : ∃ p : ℕ, p.Prime ∧ 541 < p ∧ p < 541 + OMA.S_oeis_a090680.A033677 541 :=
  ⟨547, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 541 :=
      A033677_gt_sq (n := 541) (g := 6) (by norm_num)
    omega⟩

lemma tbl_542 : ∃ p : ℕ, p.Prime ∧ 542 < p ∧ p < 542 + OMA.S_oeis_a090680.A033677 542 :=
  ⟨547, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 542 :=
      A033677_gt_sq (n := 542) (g := 5) (by norm_num)
    omega⟩

lemma tbl_543 : ∃ p : ℕ, p.Prime ∧ 543 < p ∧ p < 543 + OMA.S_oeis_a090680.A033677 543 :=
  ⟨547, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 543 :=
      A033677_gt_sq (n := 543) (g := 4) (by norm_num)
    omega⟩

lemma tbl_544 : ∃ p : ℕ, p.Prime ∧ 544 < p ∧ p < 544 + OMA.S_oeis_a090680.A033677 544 :=
  ⟨547, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 544 :=
      A033677_gt_sq (n := 544) (g := 3) (by norm_num)
    omega⟩

lemma tbl_545 : ∃ p : ℕ, p.Prime ∧ 545 < p ∧ p < 545 + OMA.S_oeis_a090680.A033677 545 :=
  ⟨547, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 545 :=
      A033677_gt_sq (n := 545) (g := 2) (by norm_num)
    omega⟩

lemma tbl_546 : ∃ p : ℕ, p.Prime ∧ 546 < p ∧ p < 546 + OMA.S_oeis_a090680.A033677 546 :=
  ⟨547, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 546 :=
      A033677_gt_sq (n := 546) (g := 1) (by norm_num)
    omega⟩

lemma tbl_547 : ∃ p : ℕ, p.Prime ∧ 547 < p ∧ p < 547 + OMA.S_oeis_a090680.A033677 547 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 547 :=
      A033677_gt_sq (n := 547) (g := 10) (by norm_num)
    omega⟩

lemma tbl_548 : ∃ p : ℕ, p.Prime ∧ 548 < p ∧ p < 548 + OMA.S_oeis_a090680.A033677 548 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 548 :=
      A033677_gt_sq (n := 548) (g := 9) (by norm_num)
    omega⟩

lemma tbl_549 : ∃ p : ℕ, p.Prime ∧ 549 < p ∧ p < 549 + OMA.S_oeis_a090680.A033677 549 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 549 :=
      A033677_gt_sq (n := 549) (g := 8) (by norm_num)
    omega⟩

lemma tbl_550 : ∃ p : ℕ, p.Prime ∧ 550 < p ∧ p < 550 + OMA.S_oeis_a090680.A033677 550 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 550 :=
      A033677_gt_sq (n := 550) (g := 7) (by norm_num)
    omega⟩

lemma tbl_551 : ∃ p : ℕ, p.Prime ∧ 551 < p ∧ p < 551 + OMA.S_oeis_a090680.A033677 551 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 551 :=
      A033677_gt_sq (n := 551) (g := 6) (by norm_num)
    omega⟩

lemma tbl_552 : ∃ p : ℕ, p.Prime ∧ 552 < p ∧ p < 552 + OMA.S_oeis_a090680.A033677 552 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 552 :=
      A033677_gt_sq (n := 552) (g := 5) (by norm_num)
    omega⟩

lemma tbl_553 : ∃ p : ℕ, p.Prime ∧ 553 < p ∧ p < 553 + OMA.S_oeis_a090680.A033677 553 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 553 :=
      A033677_gt_sq (n := 553) (g := 4) (by norm_num)
    omega⟩

lemma tbl_554 : ∃ p : ℕ, p.Prime ∧ 554 < p ∧ p < 554 + OMA.S_oeis_a090680.A033677 554 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 554 :=
      A033677_gt_sq (n := 554) (g := 3) (by norm_num)
    omega⟩

lemma tbl_555 : ∃ p : ℕ, p.Prime ∧ 555 < p ∧ p < 555 + OMA.S_oeis_a090680.A033677 555 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 555 :=
      A033677_gt_sq (n := 555) (g := 2) (by norm_num)
    omega⟩

lemma tbl_556 : ∃ p : ℕ, p.Prime ∧ 556 < p ∧ p < 556 + OMA.S_oeis_a090680.A033677 556 :=
  ⟨557, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 556 :=
      A033677_gt_sq (n := 556) (g := 1) (by norm_num)
    omega⟩

lemma tbl_557 : ∃ p : ℕ, p.Prime ∧ 557 < p ∧ p < 557 + OMA.S_oeis_a090680.A033677 557 :=
  ⟨563, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 557 :=
      A033677_gt_sq (n := 557) (g := 6) (by norm_num)
    omega⟩

lemma tbl_558 : ∃ p : ℕ, p.Prime ∧ 558 < p ∧ p < 558 + OMA.S_oeis_a090680.A033677 558 :=
  ⟨563, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 558 :=
      A033677_gt_sq (n := 558) (g := 5) (by norm_num)
    omega⟩

lemma tbl_559 : ∃ p : ℕ, p.Prime ∧ 559 < p ∧ p < 559 + OMA.S_oeis_a090680.A033677 559 :=
  ⟨563, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 559 :=
      A033677_gt_sq (n := 559) (g := 4) (by norm_num)
    omega⟩

lemma tbl_560 : ∃ p : ℕ, p.Prime ∧ 560 < p ∧ p < 560 + OMA.S_oeis_a090680.A033677 560 :=
  ⟨563, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 560 :=
      A033677_gt_sq (n := 560) (g := 3) (by norm_num)
    omega⟩

lemma tbl_561 : ∃ p : ℕ, p.Prime ∧ 561 < p ∧ p < 561 + OMA.S_oeis_a090680.A033677 561 :=
  ⟨563, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 561 :=
      A033677_gt_sq (n := 561) (g := 2) (by norm_num)
    omega⟩

lemma tbl_562 : ∃ p : ℕ, p.Prime ∧ 562 < p ∧ p < 562 + OMA.S_oeis_a090680.A033677 562 :=
  ⟨563, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 562 :=
      A033677_gt_sq (n := 562) (g := 1) (by norm_num)
    omega⟩

lemma tbl_563 : ∃ p : ℕ, p.Prime ∧ 563 < p ∧ p < 563 + OMA.S_oeis_a090680.A033677 563 :=
  ⟨569, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 563 :=
      A033677_gt_sq (n := 563) (g := 6) (by norm_num)
    omega⟩

lemma tbl_564 : ∃ p : ℕ, p.Prime ∧ 564 < p ∧ p < 564 + OMA.S_oeis_a090680.A033677 564 :=
  ⟨569, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 564 :=
      A033677_gt_sq (n := 564) (g := 5) (by norm_num)
    omega⟩

lemma tbl_565 : ∃ p : ℕ, p.Prime ∧ 565 < p ∧ p < 565 + OMA.S_oeis_a090680.A033677 565 :=
  ⟨569, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 565 :=
      A033677_gt_sq (n := 565) (g := 4) (by norm_num)
    omega⟩

lemma tbl_566 : ∃ p : ℕ, p.Prime ∧ 566 < p ∧ p < 566 + OMA.S_oeis_a090680.A033677 566 :=
  ⟨569, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 566 :=
      A033677_gt_sq (n := 566) (g := 3) (by norm_num)
    omega⟩

lemma tbl_567 : ∃ p : ℕ, p.Prime ∧ 567 < p ∧ p < 567 + OMA.S_oeis_a090680.A033677 567 :=
  ⟨569, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 567 :=
      A033677_gt_sq (n := 567) (g := 2) (by norm_num)
    omega⟩

lemma tbl_568 : ∃ p : ℕ, p.Prime ∧ 568 < p ∧ p < 568 + OMA.S_oeis_a090680.A033677 568 :=
  ⟨569, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 568 :=
      A033677_gt_sq (n := 568) (g := 1) (by norm_num)
    omega⟩

lemma tbl_569 : ∃ p : ℕ, p.Prime ∧ 569 < p ∧ p < 569 + OMA.S_oeis_a090680.A033677 569 :=
  ⟨571, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 569 :=
      A033677_gt_sq (n := 569) (g := 2) (by norm_num)
    omega⟩

lemma tbl_570 : ∃ p : ℕ, p.Prime ∧ 570 < p ∧ p < 570 + OMA.S_oeis_a090680.A033677 570 :=
  ⟨571, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 570 :=
      A033677_gt_sq (n := 570) (g := 1) (by norm_num)
    omega⟩

lemma tbl_571 : ∃ p : ℕ, p.Prime ∧ 571 < p ∧ p < 571 + OMA.S_oeis_a090680.A033677 571 :=
  ⟨577, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 571 :=
      A033677_gt_sq (n := 571) (g := 6) (by norm_num)
    omega⟩

lemma tbl_572 : ∃ p : ℕ, p.Prime ∧ 572 < p ∧ p < 572 + OMA.S_oeis_a090680.A033677 572 :=
  ⟨577, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 572 :=
      A033677_gt_sq (n := 572) (g := 5) (by norm_num)
    omega⟩

lemma tbl_573 : ∃ p : ℕ, p.Prime ∧ 573 < p ∧ p < 573 + OMA.S_oeis_a090680.A033677 573 :=
  ⟨577, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 573 :=
      A033677_gt_sq (n := 573) (g := 4) (by norm_num)
    omega⟩

lemma tbl_574 : ∃ p : ℕ, p.Prime ∧ 574 < p ∧ p < 574 + OMA.S_oeis_a090680.A033677 574 :=
  ⟨577, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 574 :=
      A033677_gt_sq (n := 574) (g := 3) (by norm_num)
    omega⟩

lemma tbl_575 : ∃ p : ℕ, p.Prime ∧ 575 < p ∧ p < 575 + OMA.S_oeis_a090680.A033677 575 :=
  ⟨577, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 575 :=
      A033677_gt_sq (n := 575) (g := 2) (by norm_num)
    omega⟩

lemma tbl_576 : ∃ p : ℕ, p.Prime ∧ 576 < p ∧ p < 576 + OMA.S_oeis_a090680.A033677 576 :=
  ⟨577, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 576 :=
      A033677_gt_sq (n := 576) (g := 1) (by norm_num)
    omega⟩

lemma tbl_577 : ∃ p : ℕ, p.Prime ∧ 577 < p ∧ p < 577 + OMA.S_oeis_a090680.A033677 577 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 577 :=
      A033677_gt_sq (n := 577) (g := 10) (by norm_num)
    omega⟩

lemma tbl_578 : ∃ p : ℕ, p.Prime ∧ 578 < p ∧ p < 578 + OMA.S_oeis_a090680.A033677 578 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 578 :=
      A033677_gt_sq (n := 578) (g := 9) (by norm_num)
    omega⟩

lemma tbl_579 : ∃ p : ℕ, p.Prime ∧ 579 < p ∧ p < 579 + OMA.S_oeis_a090680.A033677 579 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 579 :=
      A033677_gt_sq (n := 579) (g := 8) (by norm_num)
    omega⟩

lemma tbl_580 : ∃ p : ℕ, p.Prime ∧ 580 < p ∧ p < 580 + OMA.S_oeis_a090680.A033677 580 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 580 :=
      A033677_gt_sq (n := 580) (g := 7) (by norm_num)
    omega⟩

lemma tbl_581 : ∃ p : ℕ, p.Prime ∧ 581 < p ∧ p < 581 + OMA.S_oeis_a090680.A033677 581 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 581 :=
      A033677_gt_sq (n := 581) (g := 6) (by norm_num)
    omega⟩

lemma tbl_582 : ∃ p : ℕ, p.Prime ∧ 582 < p ∧ p < 582 + OMA.S_oeis_a090680.A033677 582 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 582 :=
      A033677_gt_sq (n := 582) (g := 5) (by norm_num)
    omega⟩

lemma tbl_583 : ∃ p : ℕ, p.Prime ∧ 583 < p ∧ p < 583 + OMA.S_oeis_a090680.A033677 583 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 583 :=
      A033677_gt_sq (n := 583) (g := 4) (by norm_num)
    omega⟩

lemma tbl_584 : ∃ p : ℕ, p.Prime ∧ 584 < p ∧ p < 584 + OMA.S_oeis_a090680.A033677 584 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 584 :=
      A033677_gt_sq (n := 584) (g := 3) (by norm_num)
    omega⟩

lemma tbl_585 : ∃ p : ℕ, p.Prime ∧ 585 < p ∧ p < 585 + OMA.S_oeis_a090680.A033677 585 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 585 :=
      A033677_gt_sq (n := 585) (g := 2) (by norm_num)
    omega⟩

lemma tbl_586 : ∃ p : ℕ, p.Prime ∧ 586 < p ∧ p < 586 + OMA.S_oeis_a090680.A033677 586 :=
  ⟨587, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 586 :=
      A033677_gt_sq (n := 586) (g := 1) (by norm_num)
    omega⟩

lemma tbl_587 : ∃ p : ℕ, p.Prime ∧ 587 < p ∧ p < 587 + OMA.S_oeis_a090680.A033677 587 :=
  ⟨593, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 587 :=
      A033677_gt_sq (n := 587) (g := 6) (by norm_num)
    omega⟩

lemma tbl_588 : ∃ p : ℕ, p.Prime ∧ 588 < p ∧ p < 588 + OMA.S_oeis_a090680.A033677 588 :=
  ⟨593, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 588 :=
      A033677_gt_sq (n := 588) (g := 5) (by norm_num)
    omega⟩

lemma tbl_589 : ∃ p : ℕ, p.Prime ∧ 589 < p ∧ p < 589 + OMA.S_oeis_a090680.A033677 589 :=
  ⟨593, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 589 :=
      A033677_gt_sq (n := 589) (g := 4) (by norm_num)
    omega⟩

lemma tbl_590 : ∃ p : ℕ, p.Prime ∧ 590 < p ∧ p < 590 + OMA.S_oeis_a090680.A033677 590 :=
  ⟨593, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 590 :=
      A033677_gt_sq (n := 590) (g := 3) (by norm_num)
    omega⟩

lemma tbl_591 : ∃ p : ℕ, p.Prime ∧ 591 < p ∧ p < 591 + OMA.S_oeis_a090680.A033677 591 :=
  ⟨593, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 591 :=
      A033677_gt_sq (n := 591) (g := 2) (by norm_num)
    omega⟩

lemma tbl_592 : ∃ p : ℕ, p.Prime ∧ 592 < p ∧ p < 592 + OMA.S_oeis_a090680.A033677 592 :=
  ⟨593, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 592 :=
      A033677_gt_sq (n := 592) (g := 1) (by norm_num)
    omega⟩

lemma tbl_593 : ∃ p : ℕ, p.Prime ∧ 593 < p ∧ p < 593 + OMA.S_oeis_a090680.A033677 593 :=
  ⟨599, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 593 :=
      A033677_gt_sq (n := 593) (g := 6) (by norm_num)
    omega⟩

lemma tbl_594 : ∃ p : ℕ, p.Prime ∧ 594 < p ∧ p < 594 + OMA.S_oeis_a090680.A033677 594 :=
  ⟨599, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 594 :=
      A033677_gt_sq (n := 594) (g := 5) (by norm_num)
    omega⟩

lemma tbl_595 : ∃ p : ℕ, p.Prime ∧ 595 < p ∧ p < 595 + OMA.S_oeis_a090680.A033677 595 :=
  ⟨599, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 595 :=
      A033677_gt_sq (n := 595) (g := 4) (by norm_num)
    omega⟩

lemma tbl_596 : ∃ p : ℕ, p.Prime ∧ 596 < p ∧ p < 596 + OMA.S_oeis_a090680.A033677 596 :=
  ⟨599, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 596 :=
      A033677_gt_sq (n := 596) (g := 3) (by norm_num)
    omega⟩

lemma tbl_597 : ∃ p : ℕ, p.Prime ∧ 597 < p ∧ p < 597 + OMA.S_oeis_a090680.A033677 597 :=
  ⟨599, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 597 :=
      A033677_gt_sq (n := 597) (g := 2) (by norm_num)
    omega⟩

lemma tbl_598 : ∃ p : ℕ, p.Prime ∧ 598 < p ∧ p < 598 + OMA.S_oeis_a090680.A033677 598 :=
  ⟨599, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 598 :=
      A033677_gt_sq (n := 598) (g := 1) (by norm_num)
    omega⟩

lemma tbl_599 : ∃ p : ℕ, p.Prime ∧ 599 < p ∧ p < 599 + OMA.S_oeis_a090680.A033677 599 :=
  ⟨601, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 599 :=
      A033677_gt_sq (n := 599) (g := 2) (by norm_num)
    omega⟩

lemma tbl_600 : ∃ p : ℕ, p.Prime ∧ 600 < p ∧ p < 600 + OMA.S_oeis_a090680.A033677 600 :=
  ⟨601, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 600 :=
      A033677_gt_sq (n := 600) (g := 1) (by norm_num)
    omega⟩

lemma tbl_601 : ∃ p : ℕ, p.Prime ∧ 601 < p ∧ p < 601 + OMA.S_oeis_a090680.A033677 601 :=
  ⟨607, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 601 :=
      A033677_gt_sq (n := 601) (g := 6) (by norm_num)
    omega⟩

lemma tbl_602 : ∃ p : ℕ, p.Prime ∧ 602 < p ∧ p < 602 + OMA.S_oeis_a090680.A033677 602 :=
  ⟨607, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 602 :=
      A033677_gt_sq (n := 602) (g := 5) (by norm_num)
    omega⟩

lemma tbl_603 : ∃ p : ℕ, p.Prime ∧ 603 < p ∧ p < 603 + OMA.S_oeis_a090680.A033677 603 :=
  ⟨607, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 603 :=
      A033677_gt_sq (n := 603) (g := 4) (by norm_num)
    omega⟩

lemma tbl_604 : ∃ p : ℕ, p.Prime ∧ 604 < p ∧ p < 604 + OMA.S_oeis_a090680.A033677 604 :=
  ⟨607, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 604 :=
      A033677_gt_sq (n := 604) (g := 3) (by norm_num)
    omega⟩

lemma tbl_605 : ∃ p : ℕ, p.Prime ∧ 605 < p ∧ p < 605 + OMA.S_oeis_a090680.A033677 605 :=
  ⟨607, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 605 :=
      A033677_gt_sq (n := 605) (g := 2) (by norm_num)
    omega⟩

lemma tbl_606 : ∃ p : ℕ, p.Prime ∧ 606 < p ∧ p < 606 + OMA.S_oeis_a090680.A033677 606 :=
  ⟨607, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 606 :=
      A033677_gt_sq (n := 606) (g := 1) (by norm_num)
    omega⟩

lemma tbl_607 : ∃ p : ℕ, p.Prime ∧ 607 < p ∧ p < 607 + OMA.S_oeis_a090680.A033677 607 :=
  ⟨613, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 607 :=
      A033677_gt_sq (n := 607) (g := 6) (by norm_num)
    omega⟩

lemma tbl_608 : ∃ p : ℕ, p.Prime ∧ 608 < p ∧ p < 608 + OMA.S_oeis_a090680.A033677 608 :=
  ⟨613, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 608 :=
      A033677_gt_sq (n := 608) (g := 5) (by norm_num)
    omega⟩

lemma tbl_609 : ∃ p : ℕ, p.Prime ∧ 609 < p ∧ p < 609 + OMA.S_oeis_a090680.A033677 609 :=
  ⟨613, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 609 :=
      A033677_gt_sq (n := 609) (g := 4) (by norm_num)
    omega⟩

lemma tbl_610 : ∃ p : ℕ, p.Prime ∧ 610 < p ∧ p < 610 + OMA.S_oeis_a090680.A033677 610 :=
  ⟨613, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 610 :=
      A033677_gt_sq (n := 610) (g := 3) (by norm_num)
    omega⟩

lemma tbl_611 : ∃ p : ℕ, p.Prime ∧ 611 < p ∧ p < 611 + OMA.S_oeis_a090680.A033677 611 :=
  ⟨613, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 611 :=
      A033677_gt_sq (n := 611) (g := 2) (by norm_num)
    omega⟩

lemma tbl_612 : ∃ p : ℕ, p.Prime ∧ 612 < p ∧ p < 612 + OMA.S_oeis_a090680.A033677 612 :=
  ⟨613, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 612 :=
      A033677_gt_sq (n := 612) (g := 1) (by norm_num)
    omega⟩

lemma tbl_613 : ∃ p : ℕ, p.Prime ∧ 613 < p ∧ p < 613 + OMA.S_oeis_a090680.A033677 613 :=
  ⟨617, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 613 :=
      A033677_gt_sq (n := 613) (g := 4) (by norm_num)
    omega⟩

lemma tbl_614 : ∃ p : ℕ, p.Prime ∧ 614 < p ∧ p < 614 + OMA.S_oeis_a090680.A033677 614 :=
  ⟨617, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 614 :=
      A033677_gt_sq (n := 614) (g := 3) (by norm_num)
    omega⟩

lemma tbl_615 : ∃ p : ℕ, p.Prime ∧ 615 < p ∧ p < 615 + OMA.S_oeis_a090680.A033677 615 :=
  ⟨617, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 615 :=
      A033677_gt_sq (n := 615) (g := 2) (by norm_num)
    omega⟩

lemma tbl_616 : ∃ p : ℕ, p.Prime ∧ 616 < p ∧ p < 616 + OMA.S_oeis_a090680.A033677 616 :=
  ⟨617, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 616 :=
      A033677_gt_sq (n := 616) (g := 1) (by norm_num)
    omega⟩

lemma tbl_617 : ∃ p : ℕ, p.Prime ∧ 617 < p ∧ p < 617 + OMA.S_oeis_a090680.A033677 617 :=
  ⟨619, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 617 :=
      A033677_gt_sq (n := 617) (g := 2) (by norm_num)
    omega⟩

lemma tbl_618 : ∃ p : ℕ, p.Prime ∧ 618 < p ∧ p < 618 + OMA.S_oeis_a090680.A033677 618 :=
  ⟨619, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 618 :=
      A033677_gt_sq (n := 618) (g := 1) (by norm_num)
    omega⟩

lemma tbl_619 : ∃ p : ℕ, p.Prime ∧ 619 < p ∧ p < 619 + OMA.S_oeis_a090680.A033677 619 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 619 :=
      A033677_gt_sq (n := 619) (g := 12) (by norm_num)
    omega⟩

lemma tbl_620 : ∃ p : ℕ, p.Prime ∧ 620 < p ∧ p < 620 + OMA.S_oeis_a090680.A033677 620 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 620 :=
      A033677_gt_sq (n := 620) (g := 11) (by norm_num)
    omega⟩

lemma tbl_621 : ∃ p : ℕ, p.Prime ∧ 621 < p ∧ p < 621 + OMA.S_oeis_a090680.A033677 621 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 621 :=
      A033677_gt_sq (n := 621) (g := 10) (by norm_num)
    omega⟩

lemma tbl_622 : ∃ p : ℕ, p.Prime ∧ 622 < p ∧ p < 622 + OMA.S_oeis_a090680.A033677 622 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 622 :=
      A033677_gt_sq (n := 622) (g := 9) (by norm_num)
    omega⟩

lemma tbl_623 : ∃ p : ℕ, p.Prime ∧ 623 < p ∧ p < 623 + OMA.S_oeis_a090680.A033677 623 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 623 :=
      A033677_gt_sq (n := 623) (g := 8) (by norm_num)
    omega⟩

lemma tbl_624 : ∃ p : ℕ, p.Prime ∧ 624 < p ∧ p < 624 + OMA.S_oeis_a090680.A033677 624 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 624 :=
      A033677_gt_sq (n := 624) (g := 7) (by norm_num)
    omega⟩

lemma tbl_625 : ∃ p : ℕ, p.Prime ∧ 625 < p ∧ p < 625 + OMA.S_oeis_a090680.A033677 625 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 625 :=
      A033677_gt_sq (n := 625) (g := 6) (by norm_num)
    omega⟩

lemma tbl_626 : ∃ p : ℕ, p.Prime ∧ 626 < p ∧ p < 626 + OMA.S_oeis_a090680.A033677 626 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 626 :=
      A033677_gt_sq (n := 626) (g := 5) (by norm_num)
    omega⟩

lemma tbl_627 : ∃ p : ℕ, p.Prime ∧ 627 < p ∧ p < 627 + OMA.S_oeis_a090680.A033677 627 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 627 :=
      A033677_gt_sq (n := 627) (g := 4) (by norm_num)
    omega⟩

lemma tbl_628 : ∃ p : ℕ, p.Prime ∧ 628 < p ∧ p < 628 + OMA.S_oeis_a090680.A033677 628 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 628 :=
      A033677_gt_sq (n := 628) (g := 3) (by norm_num)
    omega⟩

lemma tbl_629 : ∃ p : ℕ, p.Prime ∧ 629 < p ∧ p < 629 + OMA.S_oeis_a090680.A033677 629 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 629 :=
      A033677_gt_sq (n := 629) (g := 2) (by norm_num)
    omega⟩

lemma tbl_630 : ∃ p : ℕ, p.Prime ∧ 630 < p ∧ p < 630 + OMA.S_oeis_a090680.A033677 630 :=
  ⟨631, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 630 :=
      A033677_gt_sq (n := 630) (g := 1) (by norm_num)
    omega⟩

lemma tbl_631 : ∃ p : ℕ, p.Prime ∧ 631 < p ∧ p < 631 + OMA.S_oeis_a090680.A033677 631 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 631 :=
      A033677_gt_sq (n := 631) (g := 10) (by norm_num)
    omega⟩

lemma tbl_632 : ∃ p : ℕ, p.Prime ∧ 632 < p ∧ p < 632 + OMA.S_oeis_a090680.A033677 632 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 632 :=
      A033677_gt_sq (n := 632) (g := 9) (by norm_num)
    omega⟩

lemma tbl_633 : ∃ p : ℕ, p.Prime ∧ 633 < p ∧ p < 633 + OMA.S_oeis_a090680.A033677 633 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 633 :=
      A033677_gt_sq (n := 633) (g := 8) (by norm_num)
    omega⟩

lemma tbl_634 : ∃ p : ℕ, p.Prime ∧ 634 < p ∧ p < 634 + OMA.S_oeis_a090680.A033677 634 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 634 :=
      A033677_gt_sq (n := 634) (g := 7) (by norm_num)
    omega⟩

lemma tbl_635 : ∃ p : ℕ, p.Prime ∧ 635 < p ∧ p < 635 + OMA.S_oeis_a090680.A033677 635 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 635 :=
      A033677_gt_sq (n := 635) (g := 6) (by norm_num)
    omega⟩

lemma tbl_636 : ∃ p : ℕ, p.Prime ∧ 636 < p ∧ p < 636 + OMA.S_oeis_a090680.A033677 636 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 636 :=
      A033677_gt_sq (n := 636) (g := 5) (by norm_num)
    omega⟩

lemma tbl_637 : ∃ p : ℕ, p.Prime ∧ 637 < p ∧ p < 637 + OMA.S_oeis_a090680.A033677 637 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 637 :=
      A033677_gt_sq (n := 637) (g := 4) (by norm_num)
    omega⟩

lemma tbl_638 : ∃ p : ℕ, p.Prime ∧ 638 < p ∧ p < 638 + OMA.S_oeis_a090680.A033677 638 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 638 :=
      A033677_gt_sq (n := 638) (g := 3) (by norm_num)
    omega⟩

lemma tbl_639 : ∃ p : ℕ, p.Prime ∧ 639 < p ∧ p < 639 + OMA.S_oeis_a090680.A033677 639 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 639 :=
      A033677_gt_sq (n := 639) (g := 2) (by norm_num)
    omega⟩

lemma tbl_640 : ∃ p : ℕ, p.Prime ∧ 640 < p ∧ p < 640 + OMA.S_oeis_a090680.A033677 640 :=
  ⟨641, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 640 :=
      A033677_gt_sq (n := 640) (g := 1) (by norm_num)
    omega⟩

lemma tbl_641 : ∃ p : ℕ, p.Prime ∧ 641 < p ∧ p < 641 + OMA.S_oeis_a090680.A033677 641 :=
  ⟨643, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 641 :=
      A033677_gt_sq (n := 641) (g := 2) (by norm_num)
    omega⟩

lemma tbl_642 : ∃ p : ℕ, p.Prime ∧ 642 < p ∧ p < 642 + OMA.S_oeis_a090680.A033677 642 :=
  ⟨643, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 642 :=
      A033677_gt_sq (n := 642) (g := 1) (by norm_num)
    omega⟩

lemma tbl_643 : ∃ p : ℕ, p.Prime ∧ 643 < p ∧ p < 643 + OMA.S_oeis_a090680.A033677 643 :=
  ⟨647, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 643 :=
      A033677_gt_sq (n := 643) (g := 4) (by norm_num)
    omega⟩

lemma tbl_644 : ∃ p : ℕ, p.Prime ∧ 644 < p ∧ p < 644 + OMA.S_oeis_a090680.A033677 644 :=
  ⟨647, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 644 :=
      A033677_gt_sq (n := 644) (g := 3) (by norm_num)
    omega⟩

lemma tbl_645 : ∃ p : ℕ, p.Prime ∧ 645 < p ∧ p < 645 + OMA.S_oeis_a090680.A033677 645 :=
  ⟨647, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 645 :=
      A033677_gt_sq (n := 645) (g := 2) (by norm_num)
    omega⟩

lemma tbl_646 : ∃ p : ℕ, p.Prime ∧ 646 < p ∧ p < 646 + OMA.S_oeis_a090680.A033677 646 :=
  ⟨647, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 646 :=
      A033677_gt_sq (n := 646) (g := 1) (by norm_num)
    omega⟩

lemma tbl_647 : ∃ p : ℕ, p.Prime ∧ 647 < p ∧ p < 647 + OMA.S_oeis_a090680.A033677 647 :=
  ⟨653, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 647 :=
      A033677_gt_sq (n := 647) (g := 6) (by norm_num)
    omega⟩

lemma tbl_648 : ∃ p : ℕ, p.Prime ∧ 648 < p ∧ p < 648 + OMA.S_oeis_a090680.A033677 648 :=
  ⟨653, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 648 :=
      A033677_gt_sq (n := 648) (g := 5) (by norm_num)
    omega⟩

lemma tbl_649 : ∃ p : ℕ, p.Prime ∧ 649 < p ∧ p < 649 + OMA.S_oeis_a090680.A033677 649 :=
  ⟨653, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 649 :=
      A033677_gt_sq (n := 649) (g := 4) (by norm_num)
    omega⟩

lemma tbl_650 : ∃ p : ℕ, p.Prime ∧ 650 < p ∧ p < 650 + OMA.S_oeis_a090680.A033677 650 :=
  ⟨653, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 650 :=
      A033677_gt_sq (n := 650) (g := 3) (by norm_num)
    omega⟩

lemma tbl_651 : ∃ p : ℕ, p.Prime ∧ 651 < p ∧ p < 651 + OMA.S_oeis_a090680.A033677 651 :=
  ⟨653, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 651 :=
      A033677_gt_sq (n := 651) (g := 2) (by norm_num)
    omega⟩

lemma tbl_652 : ∃ p : ℕ, p.Prime ∧ 652 < p ∧ p < 652 + OMA.S_oeis_a090680.A033677 652 :=
  ⟨653, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 652 :=
      A033677_gt_sq (n := 652) (g := 1) (by norm_num)
    omega⟩

lemma tbl_653 : ∃ p : ℕ, p.Prime ∧ 653 < p ∧ p < 653 + OMA.S_oeis_a090680.A033677 653 :=
  ⟨659, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 653 :=
      A033677_gt_sq (n := 653) (g := 6) (by norm_num)
    omega⟩

lemma tbl_654 : ∃ p : ℕ, p.Prime ∧ 654 < p ∧ p < 654 + OMA.S_oeis_a090680.A033677 654 :=
  ⟨659, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 654 :=
      A033677_gt_sq (n := 654) (g := 5) (by norm_num)
    omega⟩

lemma tbl_655 : ∃ p : ℕ, p.Prime ∧ 655 < p ∧ p < 655 + OMA.S_oeis_a090680.A033677 655 :=
  ⟨659, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 655 :=
      A033677_gt_sq (n := 655) (g := 4) (by norm_num)
    omega⟩

lemma tbl_656 : ∃ p : ℕ, p.Prime ∧ 656 < p ∧ p < 656 + OMA.S_oeis_a090680.A033677 656 :=
  ⟨659, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 656 :=
      A033677_gt_sq (n := 656) (g := 3) (by norm_num)
    omega⟩

lemma tbl_657 : ∃ p : ℕ, p.Prime ∧ 657 < p ∧ p < 657 + OMA.S_oeis_a090680.A033677 657 :=
  ⟨659, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 657 :=
      A033677_gt_sq (n := 657) (g := 2) (by norm_num)
    omega⟩

lemma tbl_658 : ∃ p : ℕ, p.Prime ∧ 658 < p ∧ p < 658 + OMA.S_oeis_a090680.A033677 658 :=
  ⟨659, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 658 :=
      A033677_gt_sq (n := 658) (g := 1) (by norm_num)
    omega⟩

lemma tbl_659 : ∃ p : ℕ, p.Prime ∧ 659 < p ∧ p < 659 + OMA.S_oeis_a090680.A033677 659 :=
  ⟨661, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 659 :=
      A033677_gt_sq (n := 659) (g := 2) (by norm_num)
    omega⟩

lemma tbl_660 : ∃ p : ℕ, p.Prime ∧ 660 < p ∧ p < 660 + OMA.S_oeis_a090680.A033677 660 :=
  ⟨661, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 660 :=
      A033677_gt_sq (n := 660) (g := 1) (by norm_num)
    omega⟩

lemma tbl_661 : ∃ p : ℕ, p.Prime ∧ 661 < p ∧ p < 661 + OMA.S_oeis_a090680.A033677 661 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 661 :=
      A033677_gt_sq (n := 661) (g := 12) (by norm_num)
    omega⟩

lemma tbl_662 : ∃ p : ℕ, p.Prime ∧ 662 < p ∧ p < 662 + OMA.S_oeis_a090680.A033677 662 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 662 :=
      A033677_gt_sq (n := 662) (g := 11) (by norm_num)
    omega⟩

lemma tbl_663 : ∃ p : ℕ, p.Prime ∧ 663 < p ∧ p < 663 + OMA.S_oeis_a090680.A033677 663 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 663 :=
      A033677_gt_sq (n := 663) (g := 10) (by norm_num)
    omega⟩

lemma tbl_664 : ∃ p : ℕ, p.Prime ∧ 664 < p ∧ p < 664 + OMA.S_oeis_a090680.A033677 664 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 664 :=
      A033677_gt_sq (n := 664) (g := 9) (by norm_num)
    omega⟩

lemma tbl_665 : ∃ p : ℕ, p.Prime ∧ 665 < p ∧ p < 665 + OMA.S_oeis_a090680.A033677 665 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 665 :=
      A033677_gt_sq (n := 665) (g := 8) (by norm_num)
    omega⟩

lemma tbl_666 : ∃ p : ℕ, p.Prime ∧ 666 < p ∧ p < 666 + OMA.S_oeis_a090680.A033677 666 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 666 :=
      A033677_gt_sq (n := 666) (g := 7) (by norm_num)
    omega⟩

lemma tbl_667 : ∃ p : ℕ, p.Prime ∧ 667 < p ∧ p < 667 + OMA.S_oeis_a090680.A033677 667 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 667 :=
      A033677_gt_sq (n := 667) (g := 6) (by norm_num)
    omega⟩

lemma tbl_668 : ∃ p : ℕ, p.Prime ∧ 668 < p ∧ p < 668 + OMA.S_oeis_a090680.A033677 668 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 668 :=
      A033677_gt_sq (n := 668) (g := 5) (by norm_num)
    omega⟩

lemma tbl_669 : ∃ p : ℕ, p.Prime ∧ 669 < p ∧ p < 669 + OMA.S_oeis_a090680.A033677 669 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 669 :=
      A033677_gt_sq (n := 669) (g := 4) (by norm_num)
    omega⟩

lemma tbl_670 : ∃ p : ℕ, p.Prime ∧ 670 < p ∧ p < 670 + OMA.S_oeis_a090680.A033677 670 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 670 :=
      A033677_gt_sq (n := 670) (g := 3) (by norm_num)
    omega⟩

lemma tbl_671 : ∃ p : ℕ, p.Prime ∧ 671 < p ∧ p < 671 + OMA.S_oeis_a090680.A033677 671 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 671 :=
      A033677_gt_sq (n := 671) (g := 2) (by norm_num)
    omega⟩

lemma tbl_672 : ∃ p : ℕ, p.Prime ∧ 672 < p ∧ p < 672 + OMA.S_oeis_a090680.A033677 672 :=
  ⟨673, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 672 :=
      A033677_gt_sq (n := 672) (g := 1) (by norm_num)
    omega⟩

lemma tbl_673 : ∃ p : ℕ, p.Prime ∧ 673 < p ∧ p < 673 + OMA.S_oeis_a090680.A033677 673 :=
  ⟨677, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 673 :=
      A033677_gt_sq (n := 673) (g := 4) (by norm_num)
    omega⟩

lemma tbl_674 : ∃ p : ℕ, p.Prime ∧ 674 < p ∧ p < 674 + OMA.S_oeis_a090680.A033677 674 :=
  ⟨677, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 674 :=
      A033677_gt_sq (n := 674) (g := 3) (by norm_num)
    omega⟩

lemma tbl_675 : ∃ p : ℕ, p.Prime ∧ 675 < p ∧ p < 675 + OMA.S_oeis_a090680.A033677 675 :=
  ⟨677, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 675 :=
      A033677_gt_sq (n := 675) (g := 2) (by norm_num)
    omega⟩

lemma tbl_676 : ∃ p : ℕ, p.Prime ∧ 676 < p ∧ p < 676 + OMA.S_oeis_a090680.A033677 676 :=
  ⟨677, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 676 :=
      A033677_gt_sq (n := 676) (g := 1) (by norm_num)
    omega⟩

lemma tbl_677 : ∃ p : ℕ, p.Prime ∧ 677 < p ∧ p < 677 + OMA.S_oeis_a090680.A033677 677 :=
  ⟨683, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 677 :=
      A033677_gt_sq (n := 677) (g := 6) (by norm_num)
    omega⟩

lemma tbl_678 : ∃ p : ℕ, p.Prime ∧ 678 < p ∧ p < 678 + OMA.S_oeis_a090680.A033677 678 :=
  ⟨683, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 678 :=
      A033677_gt_sq (n := 678) (g := 5) (by norm_num)
    omega⟩

lemma tbl_679 : ∃ p : ℕ, p.Prime ∧ 679 < p ∧ p < 679 + OMA.S_oeis_a090680.A033677 679 :=
  ⟨683, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 679 :=
      A033677_gt_sq (n := 679) (g := 4) (by norm_num)
    omega⟩

lemma tbl_680 : ∃ p : ℕ, p.Prime ∧ 680 < p ∧ p < 680 + OMA.S_oeis_a090680.A033677 680 :=
  ⟨683, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 680 :=
      A033677_gt_sq (n := 680) (g := 3) (by norm_num)
    omega⟩

lemma tbl_681 : ∃ p : ℕ, p.Prime ∧ 681 < p ∧ p < 681 + OMA.S_oeis_a090680.A033677 681 :=
  ⟨683, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 681 :=
      A033677_gt_sq (n := 681) (g := 2) (by norm_num)
    omega⟩

lemma tbl_682 : ∃ p : ℕ, p.Prime ∧ 682 < p ∧ p < 682 + OMA.S_oeis_a090680.A033677 682 :=
  ⟨683, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 682 :=
      A033677_gt_sq (n := 682) (g := 1) (by norm_num)
    omega⟩

lemma tbl_683 : ∃ p : ℕ, p.Prime ∧ 683 < p ∧ p < 683 + OMA.S_oeis_a090680.A033677 683 :=
  ⟨691, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 683 :=
      A033677_gt_sq (n := 683) (g := 8) (by norm_num)
    omega⟩

lemma tbl_684 : ∃ p : ℕ, p.Prime ∧ 684 < p ∧ p < 684 + OMA.S_oeis_a090680.A033677 684 :=
  ⟨691, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 684 :=
      A033677_gt_sq (n := 684) (g := 7) (by norm_num)
    omega⟩

lemma tbl_685 : ∃ p : ℕ, p.Prime ∧ 685 < p ∧ p < 685 + OMA.S_oeis_a090680.A033677 685 :=
  ⟨691, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 685 :=
      A033677_gt_sq (n := 685) (g := 6) (by norm_num)
    omega⟩

lemma tbl_686 : ∃ p : ℕ, p.Prime ∧ 686 < p ∧ p < 686 + OMA.S_oeis_a090680.A033677 686 :=
  ⟨691, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 686 :=
      A033677_gt_sq (n := 686) (g := 5) (by norm_num)
    omega⟩

lemma tbl_687 : ∃ p : ℕ, p.Prime ∧ 687 < p ∧ p < 687 + OMA.S_oeis_a090680.A033677 687 :=
  ⟨691, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 687 :=
      A033677_gt_sq (n := 687) (g := 4) (by norm_num)
    omega⟩

lemma tbl_688 : ∃ p : ℕ, p.Prime ∧ 688 < p ∧ p < 688 + OMA.S_oeis_a090680.A033677 688 :=
  ⟨691, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 688 :=
      A033677_gt_sq (n := 688) (g := 3) (by norm_num)
    omega⟩

lemma tbl_689 : ∃ p : ℕ, p.Prime ∧ 689 < p ∧ p < 689 + OMA.S_oeis_a090680.A033677 689 :=
  ⟨691, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 689 :=
      A033677_gt_sq (n := 689) (g := 2) (by norm_num)
    omega⟩

lemma tbl_690 : ∃ p : ℕ, p.Prime ∧ 690 < p ∧ p < 690 + OMA.S_oeis_a090680.A033677 690 :=
  ⟨691, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 690 :=
      A033677_gt_sq (n := 690) (g := 1) (by norm_num)
    omega⟩

lemma tbl_691 : ∃ p : ℕ, p.Prime ∧ 691 < p ∧ p < 691 + OMA.S_oeis_a090680.A033677 691 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 691 :=
      A033677_gt_sq (n := 691) (g := 10) (by norm_num)
    omega⟩

lemma tbl_692 : ∃ p : ℕ, p.Prime ∧ 692 < p ∧ p < 692 + OMA.S_oeis_a090680.A033677 692 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 692 :=
      A033677_gt_sq (n := 692) (g := 9) (by norm_num)
    omega⟩

lemma tbl_693 : ∃ p : ℕ, p.Prime ∧ 693 < p ∧ p < 693 + OMA.S_oeis_a090680.A033677 693 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 693 :=
      A033677_gt_sq (n := 693) (g := 8) (by norm_num)
    omega⟩

lemma tbl_694 : ∃ p : ℕ, p.Prime ∧ 694 < p ∧ p < 694 + OMA.S_oeis_a090680.A033677 694 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 694 :=
      A033677_gt_sq (n := 694) (g := 7) (by norm_num)
    omega⟩

lemma tbl_695 : ∃ p : ℕ, p.Prime ∧ 695 < p ∧ p < 695 + OMA.S_oeis_a090680.A033677 695 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 695 :=
      A033677_gt_sq (n := 695) (g := 6) (by norm_num)
    omega⟩

lemma tbl_696 : ∃ p : ℕ, p.Prime ∧ 696 < p ∧ p < 696 + OMA.S_oeis_a090680.A033677 696 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 696 :=
      A033677_gt_sq (n := 696) (g := 5) (by norm_num)
    omega⟩

lemma tbl_697 : ∃ p : ℕ, p.Prime ∧ 697 < p ∧ p < 697 + OMA.S_oeis_a090680.A033677 697 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 697 :=
      A033677_gt_sq (n := 697) (g := 4) (by norm_num)
    omega⟩

lemma tbl_698 : ∃ p : ℕ, p.Prime ∧ 698 < p ∧ p < 698 + OMA.S_oeis_a090680.A033677 698 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 698 :=
      A033677_gt_sq (n := 698) (g := 3) (by norm_num)
    omega⟩

lemma tbl_699 : ∃ p : ℕ, p.Prime ∧ 699 < p ∧ p < 699 + OMA.S_oeis_a090680.A033677 699 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 699 :=
      A033677_gt_sq (n := 699) (g := 2) (by norm_num)
    omega⟩

lemma tbl_700 : ∃ p : ℕ, p.Prime ∧ 700 < p ∧ p < 700 + OMA.S_oeis_a090680.A033677 700 :=
  ⟨701, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 700 :=
      A033677_gt_sq (n := 700) (g := 1) (by norm_num)
    omega⟩

lemma tbl_701 : ∃ p : ℕ, p.Prime ∧ 701 < p ∧ p < 701 + OMA.S_oeis_a090680.A033677 701 :=
  ⟨709, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 701 :=
      A033677_gt_sq (n := 701) (g := 8) (by norm_num)
    omega⟩

lemma tbl_702 : ∃ p : ℕ, p.Prime ∧ 702 < p ∧ p < 702 + OMA.S_oeis_a090680.A033677 702 :=
  ⟨709, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 702 :=
      A033677_gt_sq (n := 702) (g := 7) (by norm_num)
    omega⟩

lemma tbl_703 : ∃ p : ℕ, p.Prime ∧ 703 < p ∧ p < 703 + OMA.S_oeis_a090680.A033677 703 :=
  ⟨709, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 703 :=
      A033677_gt_sq (n := 703) (g := 6) (by norm_num)
    omega⟩

lemma tbl_704 : ∃ p : ℕ, p.Prime ∧ 704 < p ∧ p < 704 + OMA.S_oeis_a090680.A033677 704 :=
  ⟨709, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 704 :=
      A033677_gt_sq (n := 704) (g := 5) (by norm_num)
    omega⟩

lemma tbl_705 : ∃ p : ℕ, p.Prime ∧ 705 < p ∧ p < 705 + OMA.S_oeis_a090680.A033677 705 :=
  ⟨709, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 705 :=
      A033677_gt_sq (n := 705) (g := 4) (by norm_num)
    omega⟩

lemma tbl_706 : ∃ p : ℕ, p.Prime ∧ 706 < p ∧ p < 706 + OMA.S_oeis_a090680.A033677 706 :=
  ⟨709, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 706 :=
      A033677_gt_sq (n := 706) (g := 3) (by norm_num)
    omega⟩

lemma tbl_707 : ∃ p : ℕ, p.Prime ∧ 707 < p ∧ p < 707 + OMA.S_oeis_a090680.A033677 707 :=
  ⟨709, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 707 :=
      A033677_gt_sq (n := 707) (g := 2) (by norm_num)
    omega⟩

lemma tbl_708 : ∃ p : ℕ, p.Prime ∧ 708 < p ∧ p < 708 + OMA.S_oeis_a090680.A033677 708 :=
  ⟨709, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 708 :=
      A033677_gt_sq (n := 708) (g := 1) (by norm_num)
    omega⟩

lemma tbl_709 : ∃ p : ℕ, p.Prime ∧ 709 < p ∧ p < 709 + OMA.S_oeis_a090680.A033677 709 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 709 :=
      A033677_gt_sq (n := 709) (g := 10) (by norm_num)
    omega⟩

lemma tbl_710 : ∃ p : ℕ, p.Prime ∧ 710 < p ∧ p < 710 + OMA.S_oeis_a090680.A033677 710 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 710 :=
      A033677_gt_sq (n := 710) (g := 9) (by norm_num)
    omega⟩

lemma tbl_711 : ∃ p : ℕ, p.Prime ∧ 711 < p ∧ p < 711 + OMA.S_oeis_a090680.A033677 711 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 711 :=
      A033677_gt_sq (n := 711) (g := 8) (by norm_num)
    omega⟩

lemma tbl_712 : ∃ p : ℕ, p.Prime ∧ 712 < p ∧ p < 712 + OMA.S_oeis_a090680.A033677 712 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 712 :=
      A033677_gt_sq (n := 712) (g := 7) (by norm_num)
    omega⟩

lemma tbl_713 : ∃ p : ℕ, p.Prime ∧ 713 < p ∧ p < 713 + OMA.S_oeis_a090680.A033677 713 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 713 :=
      A033677_gt_sq (n := 713) (g := 6) (by norm_num)
    omega⟩

lemma tbl_714 : ∃ p : ℕ, p.Prime ∧ 714 < p ∧ p < 714 + OMA.S_oeis_a090680.A033677 714 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 714 :=
      A033677_gt_sq (n := 714) (g := 5) (by norm_num)
    omega⟩

lemma tbl_715 : ∃ p : ℕ, p.Prime ∧ 715 < p ∧ p < 715 + OMA.S_oeis_a090680.A033677 715 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 715 :=
      A033677_gt_sq (n := 715) (g := 4) (by norm_num)
    omega⟩

lemma tbl_716 : ∃ p : ℕ, p.Prime ∧ 716 < p ∧ p < 716 + OMA.S_oeis_a090680.A033677 716 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 716 :=
      A033677_gt_sq (n := 716) (g := 3) (by norm_num)
    omega⟩

lemma tbl_717 : ∃ p : ℕ, p.Prime ∧ 717 < p ∧ p < 717 + OMA.S_oeis_a090680.A033677 717 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 717 :=
      A033677_gt_sq (n := 717) (g := 2) (by norm_num)
    omega⟩

lemma tbl_718 : ∃ p : ℕ, p.Prime ∧ 718 < p ∧ p < 718 + OMA.S_oeis_a090680.A033677 718 :=
  ⟨719, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 718 :=
      A033677_gt_sq (n := 718) (g := 1) (by norm_num)
    omega⟩

lemma tbl_719 : ∃ p : ℕ, p.Prime ∧ 719 < p ∧ p < 719 + OMA.S_oeis_a090680.A033677 719 :=
  ⟨727, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 719 :=
      A033677_gt_sq (n := 719) (g := 8) (by norm_num)
    omega⟩

lemma tbl_720 : ∃ p : ℕ, p.Prime ∧ 720 < p ∧ p < 720 + OMA.S_oeis_a090680.A033677 720 :=
  ⟨727, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 720 :=
      A033677_gt_sq (n := 720) (g := 7) (by norm_num)
    omega⟩

lemma tbl_721 : ∃ p : ℕ, p.Prime ∧ 721 < p ∧ p < 721 + OMA.S_oeis_a090680.A033677 721 :=
  ⟨727, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 721 :=
      A033677_gt_sq (n := 721) (g := 6) (by norm_num)
    omega⟩

lemma tbl_722 : ∃ p : ℕ, p.Prime ∧ 722 < p ∧ p < 722 + OMA.S_oeis_a090680.A033677 722 :=
  ⟨727, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 722 :=
      A033677_gt_sq (n := 722) (g := 5) (by norm_num)
    omega⟩

lemma tbl_723 : ∃ p : ℕ, p.Prime ∧ 723 < p ∧ p < 723 + OMA.S_oeis_a090680.A033677 723 :=
  ⟨727, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 723 :=
      A033677_gt_sq (n := 723) (g := 4) (by norm_num)
    omega⟩

lemma tbl_724 : ∃ p : ℕ, p.Prime ∧ 724 < p ∧ p < 724 + OMA.S_oeis_a090680.A033677 724 :=
  ⟨727, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 724 :=
      A033677_gt_sq (n := 724) (g := 3) (by norm_num)
    omega⟩

lemma tbl_725 : ∃ p : ℕ, p.Prime ∧ 725 < p ∧ p < 725 + OMA.S_oeis_a090680.A033677 725 :=
  ⟨727, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 725 :=
      A033677_gt_sq (n := 725) (g := 2) (by norm_num)
    omega⟩

lemma tbl_726 : ∃ p : ℕ, p.Prime ∧ 726 < p ∧ p < 726 + OMA.S_oeis_a090680.A033677 726 :=
  ⟨727, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 726 :=
      A033677_gt_sq (n := 726) (g := 1) (by norm_num)
    omega⟩

lemma tbl_727 : ∃ p : ℕ, p.Prime ∧ 727 < p ∧ p < 727 + OMA.S_oeis_a090680.A033677 727 :=
  ⟨733, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 727 :=
      A033677_gt_sq (n := 727) (g := 6) (by norm_num)
    omega⟩

lemma tbl_728 : ∃ p : ℕ, p.Prime ∧ 728 < p ∧ p < 728 + OMA.S_oeis_a090680.A033677 728 :=
  ⟨733, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 728 :=
      A033677_gt_sq (n := 728) (g := 5) (by norm_num)
    omega⟩

lemma tbl_729 : ∃ p : ℕ, p.Prime ∧ 729 < p ∧ p < 729 + OMA.S_oeis_a090680.A033677 729 :=
  ⟨733, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 729 :=
      A033677_gt_sq (n := 729) (g := 4) (by norm_num)
    omega⟩

lemma tbl_730 : ∃ p : ℕ, p.Prime ∧ 730 < p ∧ p < 730 + OMA.S_oeis_a090680.A033677 730 :=
  ⟨733, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 730 :=
      A033677_gt_sq (n := 730) (g := 3) (by norm_num)
    omega⟩

lemma tbl_731 : ∃ p : ℕ, p.Prime ∧ 731 < p ∧ p < 731 + OMA.S_oeis_a090680.A033677 731 :=
  ⟨733, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 731 :=
      A033677_gt_sq (n := 731) (g := 2) (by norm_num)
    omega⟩

lemma tbl_732 : ∃ p : ℕ, p.Prime ∧ 732 < p ∧ p < 732 + OMA.S_oeis_a090680.A033677 732 :=
  ⟨733, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 732 :=
      A033677_gt_sq (n := 732) (g := 1) (by norm_num)
    omega⟩

lemma tbl_733 : ∃ p : ℕ, p.Prime ∧ 733 < p ∧ p < 733 + OMA.S_oeis_a090680.A033677 733 :=
  ⟨739, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 733 :=
      A033677_gt_sq (n := 733) (g := 6) (by norm_num)
    omega⟩

lemma tbl_734 : ∃ p : ℕ, p.Prime ∧ 734 < p ∧ p < 734 + OMA.S_oeis_a090680.A033677 734 :=
  ⟨739, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 734 :=
      A033677_gt_sq (n := 734) (g := 5) (by norm_num)
    omega⟩

lemma tbl_735 : ∃ p : ℕ, p.Prime ∧ 735 < p ∧ p < 735 + OMA.S_oeis_a090680.A033677 735 :=
  ⟨739, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 735 :=
      A033677_gt_sq (n := 735) (g := 4) (by norm_num)
    omega⟩

lemma tbl_736 : ∃ p : ℕ, p.Prime ∧ 736 < p ∧ p < 736 + OMA.S_oeis_a090680.A033677 736 :=
  ⟨739, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 736 :=
      A033677_gt_sq (n := 736) (g := 3) (by norm_num)
    omega⟩

lemma tbl_737 : ∃ p : ℕ, p.Prime ∧ 737 < p ∧ p < 737 + OMA.S_oeis_a090680.A033677 737 :=
  ⟨739, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 737 :=
      A033677_gt_sq (n := 737) (g := 2) (by norm_num)
    omega⟩

lemma tbl_738 : ∃ p : ℕ, p.Prime ∧ 738 < p ∧ p < 738 + OMA.S_oeis_a090680.A033677 738 :=
  ⟨739, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 738 :=
      A033677_gt_sq (n := 738) (g := 1) (by norm_num)
    omega⟩

lemma tbl_739 : ∃ p : ℕ, p.Prime ∧ 739 < p ∧ p < 739 + OMA.S_oeis_a090680.A033677 739 :=
  ⟨743, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 739 :=
      A033677_gt_sq (n := 739) (g := 4) (by norm_num)
    omega⟩

lemma tbl_740 : ∃ p : ℕ, p.Prime ∧ 740 < p ∧ p < 740 + OMA.S_oeis_a090680.A033677 740 :=
  ⟨743, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 740 :=
      A033677_gt_sq (n := 740) (g := 3) (by norm_num)
    omega⟩

lemma tbl_741 : ∃ p : ℕ, p.Prime ∧ 741 < p ∧ p < 741 + OMA.S_oeis_a090680.A033677 741 :=
  ⟨743, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 741 :=
      A033677_gt_sq (n := 741) (g := 2) (by norm_num)
    omega⟩

lemma tbl_742 : ∃ p : ℕ, p.Prime ∧ 742 < p ∧ p < 742 + OMA.S_oeis_a090680.A033677 742 :=
  ⟨743, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 742 :=
      A033677_gt_sq (n := 742) (g := 1) (by norm_num)
    omega⟩

lemma tbl_743 : ∃ p : ℕ, p.Prime ∧ 743 < p ∧ p < 743 + OMA.S_oeis_a090680.A033677 743 :=
  ⟨751, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 743 :=
      A033677_gt_sq (n := 743) (g := 8) (by norm_num)
    omega⟩

lemma tbl_744 : ∃ p : ℕ, p.Prime ∧ 744 < p ∧ p < 744 + OMA.S_oeis_a090680.A033677 744 :=
  ⟨751, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 744 :=
      A033677_gt_sq (n := 744) (g := 7) (by norm_num)
    omega⟩

lemma tbl_745 : ∃ p : ℕ, p.Prime ∧ 745 < p ∧ p < 745 + OMA.S_oeis_a090680.A033677 745 :=
  ⟨751, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 745 :=
      A033677_gt_sq (n := 745) (g := 6) (by norm_num)
    omega⟩

lemma tbl_746 : ∃ p : ℕ, p.Prime ∧ 746 < p ∧ p < 746 + OMA.S_oeis_a090680.A033677 746 :=
  ⟨751, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 746 :=
      A033677_gt_sq (n := 746) (g := 5) (by norm_num)
    omega⟩

lemma tbl_747 : ∃ p : ℕ, p.Prime ∧ 747 < p ∧ p < 747 + OMA.S_oeis_a090680.A033677 747 :=
  ⟨751, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 747 :=
      A033677_gt_sq (n := 747) (g := 4) (by norm_num)
    omega⟩

lemma tbl_748 : ∃ p : ℕ, p.Prime ∧ 748 < p ∧ p < 748 + OMA.S_oeis_a090680.A033677 748 :=
  ⟨751, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 748 :=
      A033677_gt_sq (n := 748) (g := 3) (by norm_num)
    omega⟩

lemma tbl_749 : ∃ p : ℕ, p.Prime ∧ 749 < p ∧ p < 749 + OMA.S_oeis_a090680.A033677 749 :=
  ⟨751, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 749 :=
      A033677_gt_sq (n := 749) (g := 2) (by norm_num)
    omega⟩

lemma tbl_750 : ∃ p : ℕ, p.Prime ∧ 750 < p ∧ p < 750 + OMA.S_oeis_a090680.A033677 750 :=
  ⟨751, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 750 :=
      A033677_gt_sq (n := 750) (g := 1) (by norm_num)
    omega⟩

lemma tbl_751 : ∃ p : ℕ, p.Prime ∧ 751 < p ∧ p < 751 + OMA.S_oeis_a090680.A033677 751 :=
  ⟨757, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 751 :=
      A033677_gt_sq (n := 751) (g := 6) (by norm_num)
    omega⟩

lemma tbl_752 : ∃ p : ℕ, p.Prime ∧ 752 < p ∧ p < 752 + OMA.S_oeis_a090680.A033677 752 :=
  ⟨757, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 752 :=
      A033677_gt_sq (n := 752) (g := 5) (by norm_num)
    omega⟩

lemma tbl_753 : ∃ p : ℕ, p.Prime ∧ 753 < p ∧ p < 753 + OMA.S_oeis_a090680.A033677 753 :=
  ⟨757, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 753 :=
      A033677_gt_sq (n := 753) (g := 4) (by norm_num)
    omega⟩

lemma tbl_754 : ∃ p : ℕ, p.Prime ∧ 754 < p ∧ p < 754 + OMA.S_oeis_a090680.A033677 754 :=
  ⟨757, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 754 :=
      A033677_gt_sq (n := 754) (g := 3) (by norm_num)
    omega⟩

lemma tbl_755 : ∃ p : ℕ, p.Prime ∧ 755 < p ∧ p < 755 + OMA.S_oeis_a090680.A033677 755 :=
  ⟨757, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 755 :=
      A033677_gt_sq (n := 755) (g := 2) (by norm_num)
    omega⟩

lemma tbl_756 : ∃ p : ℕ, p.Prime ∧ 756 < p ∧ p < 756 + OMA.S_oeis_a090680.A033677 756 :=
  ⟨757, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 756 :=
      A033677_gt_sq (n := 756) (g := 1) (by norm_num)
    omega⟩

lemma tbl_757 : ∃ p : ℕ, p.Prime ∧ 757 < p ∧ p < 757 + OMA.S_oeis_a090680.A033677 757 :=
  ⟨761, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 757 :=
      A033677_gt_sq (n := 757) (g := 4) (by norm_num)
    omega⟩

lemma tbl_758 : ∃ p : ℕ, p.Prime ∧ 758 < p ∧ p < 758 + OMA.S_oeis_a090680.A033677 758 :=
  ⟨761, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 758 :=
      A033677_gt_sq (n := 758) (g := 3) (by norm_num)
    omega⟩

lemma tbl_759 : ∃ p : ℕ, p.Prime ∧ 759 < p ∧ p < 759 + OMA.S_oeis_a090680.A033677 759 :=
  ⟨761, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 759 :=
      A033677_gt_sq (n := 759) (g := 2) (by norm_num)
    omega⟩

lemma tbl_760 : ∃ p : ℕ, p.Prime ∧ 760 < p ∧ p < 760 + OMA.S_oeis_a090680.A033677 760 :=
  ⟨761, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 760 :=
      A033677_gt_sq (n := 760) (g := 1) (by norm_num)
    omega⟩

lemma tbl_761 : ∃ p : ℕ, p.Prime ∧ 761 < p ∧ p < 761 + OMA.S_oeis_a090680.A033677 761 :=
  ⟨769, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 761 :=
      A033677_gt_sq (n := 761) (g := 8) (by norm_num)
    omega⟩

lemma tbl_762 : ∃ p : ℕ, p.Prime ∧ 762 < p ∧ p < 762 + OMA.S_oeis_a090680.A033677 762 :=
  ⟨769, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 762 :=
      A033677_gt_sq (n := 762) (g := 7) (by norm_num)
    omega⟩

lemma tbl_763 : ∃ p : ℕ, p.Prime ∧ 763 < p ∧ p < 763 + OMA.S_oeis_a090680.A033677 763 :=
  ⟨769, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 763 :=
      A033677_gt_sq (n := 763) (g := 6) (by norm_num)
    omega⟩

lemma tbl_764 : ∃ p : ℕ, p.Prime ∧ 764 < p ∧ p < 764 + OMA.S_oeis_a090680.A033677 764 :=
  ⟨769, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 764 :=
      A033677_gt_sq (n := 764) (g := 5) (by norm_num)
    omega⟩

lemma tbl_765 : ∃ p : ℕ, p.Prime ∧ 765 < p ∧ p < 765 + OMA.S_oeis_a090680.A033677 765 :=
  ⟨769, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 765 :=
      A033677_gt_sq (n := 765) (g := 4) (by norm_num)
    omega⟩

lemma tbl_766 : ∃ p : ℕ, p.Prime ∧ 766 < p ∧ p < 766 + OMA.S_oeis_a090680.A033677 766 :=
  ⟨769, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 766 :=
      A033677_gt_sq (n := 766) (g := 3) (by norm_num)
    omega⟩

lemma tbl_767 : ∃ p : ℕ, p.Prime ∧ 767 < p ∧ p < 767 + OMA.S_oeis_a090680.A033677 767 :=
  ⟨769, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 767 :=
      A033677_gt_sq (n := 767) (g := 2) (by norm_num)
    omega⟩

lemma tbl_768 : ∃ p : ℕ, p.Prime ∧ 768 < p ∧ p < 768 + OMA.S_oeis_a090680.A033677 768 :=
  ⟨769, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 768 :=
      A033677_gt_sq (n := 768) (g := 1) (by norm_num)
    omega⟩

lemma tbl_769 : ∃ p : ℕ, p.Prime ∧ 769 < p ∧ p < 769 + OMA.S_oeis_a090680.A033677 769 :=
  ⟨773, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 769 :=
      A033677_gt_sq (n := 769) (g := 4) (by norm_num)
    omega⟩

lemma tbl_770 : ∃ p : ℕ, p.Prime ∧ 770 < p ∧ p < 770 + OMA.S_oeis_a090680.A033677 770 :=
  ⟨773, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 770 :=
      A033677_gt_sq (n := 770) (g := 3) (by norm_num)
    omega⟩

lemma tbl_771 : ∃ p : ℕ, p.Prime ∧ 771 < p ∧ p < 771 + OMA.S_oeis_a090680.A033677 771 :=
  ⟨773, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 771 :=
      A033677_gt_sq (n := 771) (g := 2) (by norm_num)
    omega⟩

lemma tbl_772 : ∃ p : ℕ, p.Prime ∧ 772 < p ∧ p < 772 + OMA.S_oeis_a090680.A033677 772 :=
  ⟨773, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 772 :=
      A033677_gt_sq (n := 772) (g := 1) (by norm_num)
    omega⟩

lemma tbl_773 : ∃ p : ℕ, p.Prime ∧ 773 < p ∧ p < 773 + OMA.S_oeis_a090680.A033677 773 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 14 < OMA.S_oeis_a090680.A033677 773 :=
      A033677_gt_sq (n := 773) (g := 14) (by norm_num)
    omega⟩

lemma tbl_774 : ∃ p : ℕ, p.Prime ∧ 774 < p ∧ p < 774 + OMA.S_oeis_a090680.A033677 774 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 13 < OMA.S_oeis_a090680.A033677 774 :=
      A033677_gt_sq (n := 774) (g := 13) (by norm_num)
    omega⟩

lemma tbl_775 : ∃ p : ℕ, p.Prime ∧ 775 < p ∧ p < 775 + OMA.S_oeis_a090680.A033677 775 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 775 :=
      A033677_gt_sq (n := 775) (g := 12) (by norm_num)
    omega⟩

lemma tbl_776 : ∃ p : ℕ, p.Prime ∧ 776 < p ∧ p < 776 + OMA.S_oeis_a090680.A033677 776 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 776 :=
      A033677_gt_sq (n := 776) (g := 11) (by norm_num)
    omega⟩

lemma tbl_777 : ∃ p : ℕ, p.Prime ∧ 777 < p ∧ p < 777 + OMA.S_oeis_a090680.A033677 777 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 777 :=
      A033677_gt_sq (n := 777) (g := 10) (by norm_num)
    omega⟩

lemma tbl_778 : ∃ p : ℕ, p.Prime ∧ 778 < p ∧ p < 778 + OMA.S_oeis_a090680.A033677 778 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 778 :=
      A033677_gt_sq (n := 778) (g := 9) (by norm_num)
    omega⟩

lemma tbl_779 : ∃ p : ℕ, p.Prime ∧ 779 < p ∧ p < 779 + OMA.S_oeis_a090680.A033677 779 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 779 :=
      A033677_gt_sq (n := 779) (g := 8) (by norm_num)
    omega⟩

lemma tbl_780 : ∃ p : ℕ, p.Prime ∧ 780 < p ∧ p < 780 + OMA.S_oeis_a090680.A033677 780 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 780 :=
      A033677_gt_sq (n := 780) (g := 7) (by norm_num)
    omega⟩

lemma tbl_781 : ∃ p : ℕ, p.Prime ∧ 781 < p ∧ p < 781 + OMA.S_oeis_a090680.A033677 781 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 781 :=
      A033677_gt_sq (n := 781) (g := 6) (by norm_num)
    omega⟩

lemma tbl_782 : ∃ p : ℕ, p.Prime ∧ 782 < p ∧ p < 782 + OMA.S_oeis_a090680.A033677 782 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 782 :=
      A033677_gt_sq (n := 782) (g := 5) (by norm_num)
    omega⟩

lemma tbl_783 : ∃ p : ℕ, p.Prime ∧ 783 < p ∧ p < 783 + OMA.S_oeis_a090680.A033677 783 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 783 :=
      A033677_gt_sq (n := 783) (g := 4) (by norm_num)
    omega⟩

lemma tbl_784 : ∃ p : ℕ, p.Prime ∧ 784 < p ∧ p < 784 + OMA.S_oeis_a090680.A033677 784 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 784 :=
      A033677_gt_sq (n := 784) (g := 3) (by norm_num)
    omega⟩

lemma tbl_785 : ∃ p : ℕ, p.Prime ∧ 785 < p ∧ p < 785 + OMA.S_oeis_a090680.A033677 785 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 785 :=
      A033677_gt_sq (n := 785) (g := 2) (by norm_num)
    omega⟩

lemma tbl_786 : ∃ p : ℕ, p.Prime ∧ 786 < p ∧ p < 786 + OMA.S_oeis_a090680.A033677 786 :=
  ⟨787, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 786 :=
      A033677_gt_sq (n := 786) (g := 1) (by norm_num)
    omega⟩

lemma tbl_787 : ∃ p : ℕ, p.Prime ∧ 787 < p ∧ p < 787 + OMA.S_oeis_a090680.A033677 787 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 787 :=
      A033677_gt_sq (n := 787) (g := 10) (by norm_num)
    omega⟩

lemma tbl_788 : ∃ p : ℕ, p.Prime ∧ 788 < p ∧ p < 788 + OMA.S_oeis_a090680.A033677 788 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 788 :=
      A033677_gt_sq (n := 788) (g := 9) (by norm_num)
    omega⟩

lemma tbl_789 : ∃ p : ℕ, p.Prime ∧ 789 < p ∧ p < 789 + OMA.S_oeis_a090680.A033677 789 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 789 :=
      A033677_gt_sq (n := 789) (g := 8) (by norm_num)
    omega⟩

lemma tbl_790 : ∃ p : ℕ, p.Prime ∧ 790 < p ∧ p < 790 + OMA.S_oeis_a090680.A033677 790 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 790 :=
      A033677_gt_sq (n := 790) (g := 7) (by norm_num)
    omega⟩

lemma tbl_791 : ∃ p : ℕ, p.Prime ∧ 791 < p ∧ p < 791 + OMA.S_oeis_a090680.A033677 791 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 791 :=
      A033677_gt_sq (n := 791) (g := 6) (by norm_num)
    omega⟩

lemma tbl_792 : ∃ p : ℕ, p.Prime ∧ 792 < p ∧ p < 792 + OMA.S_oeis_a090680.A033677 792 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 792 :=
      A033677_gt_sq (n := 792) (g := 5) (by norm_num)
    omega⟩

lemma tbl_793 : ∃ p : ℕ, p.Prime ∧ 793 < p ∧ p < 793 + OMA.S_oeis_a090680.A033677 793 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 793 :=
      A033677_gt_sq (n := 793) (g := 4) (by norm_num)
    omega⟩

lemma tbl_794 : ∃ p : ℕ, p.Prime ∧ 794 < p ∧ p < 794 + OMA.S_oeis_a090680.A033677 794 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 794 :=
      A033677_gt_sq (n := 794) (g := 3) (by norm_num)
    omega⟩

lemma tbl_795 : ∃ p : ℕ, p.Prime ∧ 795 < p ∧ p < 795 + OMA.S_oeis_a090680.A033677 795 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 795 :=
      A033677_gt_sq (n := 795) (g := 2) (by norm_num)
    omega⟩

lemma tbl_796 : ∃ p : ℕ, p.Prime ∧ 796 < p ∧ p < 796 + OMA.S_oeis_a090680.A033677 796 :=
  ⟨797, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 796 :=
      A033677_gt_sq (n := 796) (g := 1) (by norm_num)
    omega⟩

lemma tbl_797 : ∃ p : ℕ, p.Prime ∧ 797 < p ∧ p < 797 + OMA.S_oeis_a090680.A033677 797 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 797 :=
      A033677_gt_sq (n := 797) (g := 12) (by norm_num)
    omega⟩

lemma tbl_798 : ∃ p : ℕ, p.Prime ∧ 798 < p ∧ p < 798 + OMA.S_oeis_a090680.A033677 798 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 798 :=
      A033677_gt_sq (n := 798) (g := 11) (by norm_num)
    omega⟩

lemma tbl_799 : ∃ p : ℕ, p.Prime ∧ 799 < p ∧ p < 799 + OMA.S_oeis_a090680.A033677 799 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 799 :=
      A033677_gt_sq (n := 799) (g := 10) (by norm_num)
    omega⟩

lemma tbl_800 : ∃ p : ℕ, p.Prime ∧ 800 < p ∧ p < 800 + OMA.S_oeis_a090680.A033677 800 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 800 :=
      A033677_gt_sq (n := 800) (g := 9) (by norm_num)
    omega⟩

lemma tbl_801 : ∃ p : ℕ, p.Prime ∧ 801 < p ∧ p < 801 + OMA.S_oeis_a090680.A033677 801 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 801 :=
      A033677_gt_sq (n := 801) (g := 8) (by norm_num)
    omega⟩

lemma tbl_802 : ∃ p : ℕ, p.Prime ∧ 802 < p ∧ p < 802 + OMA.S_oeis_a090680.A033677 802 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 802 :=
      A033677_gt_sq (n := 802) (g := 7) (by norm_num)
    omega⟩

lemma tbl_803 : ∃ p : ℕ, p.Prime ∧ 803 < p ∧ p < 803 + OMA.S_oeis_a090680.A033677 803 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 803 :=
      A033677_gt_sq (n := 803) (g := 6) (by norm_num)
    omega⟩

lemma tbl_804 : ∃ p : ℕ, p.Prime ∧ 804 < p ∧ p < 804 + OMA.S_oeis_a090680.A033677 804 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 804 :=
      A033677_gt_sq (n := 804) (g := 5) (by norm_num)
    omega⟩

lemma tbl_805 : ∃ p : ℕ, p.Prime ∧ 805 < p ∧ p < 805 + OMA.S_oeis_a090680.A033677 805 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 805 :=
      A033677_gt_sq (n := 805) (g := 4) (by norm_num)
    omega⟩

lemma tbl_806 : ∃ p : ℕ, p.Prime ∧ 806 < p ∧ p < 806 + OMA.S_oeis_a090680.A033677 806 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 806 :=
      A033677_gt_sq (n := 806) (g := 3) (by norm_num)
    omega⟩

lemma tbl_807 : ∃ p : ℕ, p.Prime ∧ 807 < p ∧ p < 807 + OMA.S_oeis_a090680.A033677 807 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 807 :=
      A033677_gt_sq (n := 807) (g := 2) (by norm_num)
    omega⟩

lemma tbl_808 : ∃ p : ℕ, p.Prime ∧ 808 < p ∧ p < 808 + OMA.S_oeis_a090680.A033677 808 :=
  ⟨809, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 808 :=
      A033677_gt_sq (n := 808) (g := 1) (by norm_num)
    omega⟩

lemma tbl_809 : ∃ p : ℕ, p.Prime ∧ 809 < p ∧ p < 809 + OMA.S_oeis_a090680.A033677 809 :=
  ⟨811, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 809 :=
      A033677_gt_sq (n := 809) (g := 2) (by norm_num)
    omega⟩

lemma tbl_810 : ∃ p : ℕ, p.Prime ∧ 810 < p ∧ p < 810 + OMA.S_oeis_a090680.A033677 810 :=
  ⟨811, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 810 :=
      A033677_gt_sq (n := 810) (g := 1) (by norm_num)
    omega⟩

lemma tbl_811 : ∃ p : ℕ, p.Prime ∧ 811 < p ∧ p < 811 + OMA.S_oeis_a090680.A033677 811 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 811 :=
      A033677_gt_sq (n := 811) (g := 10) (by norm_num)
    omega⟩

lemma tbl_812 : ∃ p : ℕ, p.Prime ∧ 812 < p ∧ p < 812 + OMA.S_oeis_a090680.A033677 812 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 812 :=
      A033677_gt_sq (n := 812) (g := 9) (by norm_num)
    omega⟩

lemma tbl_813 : ∃ p : ℕ, p.Prime ∧ 813 < p ∧ p < 813 + OMA.S_oeis_a090680.A033677 813 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 813 :=
      A033677_gt_sq (n := 813) (g := 8) (by norm_num)
    omega⟩

lemma tbl_814 : ∃ p : ℕ, p.Prime ∧ 814 < p ∧ p < 814 + OMA.S_oeis_a090680.A033677 814 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 814 :=
      A033677_gt_sq (n := 814) (g := 7) (by norm_num)
    omega⟩

lemma tbl_815 : ∃ p : ℕ, p.Prime ∧ 815 < p ∧ p < 815 + OMA.S_oeis_a090680.A033677 815 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 815 :=
      A033677_gt_sq (n := 815) (g := 6) (by norm_num)
    omega⟩

lemma tbl_816 : ∃ p : ℕ, p.Prime ∧ 816 < p ∧ p < 816 + OMA.S_oeis_a090680.A033677 816 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 816 :=
      A033677_gt_sq (n := 816) (g := 5) (by norm_num)
    omega⟩

lemma tbl_817 : ∃ p : ℕ, p.Prime ∧ 817 < p ∧ p < 817 + OMA.S_oeis_a090680.A033677 817 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 817 :=
      A033677_gt_sq (n := 817) (g := 4) (by norm_num)
    omega⟩

lemma tbl_818 : ∃ p : ℕ, p.Prime ∧ 818 < p ∧ p < 818 + OMA.S_oeis_a090680.A033677 818 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 818 :=
      A033677_gt_sq (n := 818) (g := 3) (by norm_num)
    omega⟩

lemma tbl_819 : ∃ p : ℕ, p.Prime ∧ 819 < p ∧ p < 819 + OMA.S_oeis_a090680.A033677 819 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 819 :=
      A033677_gt_sq (n := 819) (g := 2) (by norm_num)
    omega⟩

lemma tbl_820 : ∃ p : ℕ, p.Prime ∧ 820 < p ∧ p < 820 + OMA.S_oeis_a090680.A033677 820 :=
  ⟨821, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 820 :=
      A033677_gt_sq (n := 820) (g := 1) (by norm_num)
    omega⟩

lemma tbl_821 : ∃ p : ℕ, p.Prime ∧ 821 < p ∧ p < 821 + OMA.S_oeis_a090680.A033677 821 :=
  ⟨823, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 821 :=
      A033677_gt_sq (n := 821) (g := 2) (by norm_num)
    omega⟩

lemma tbl_822 : ∃ p : ℕ, p.Prime ∧ 822 < p ∧ p < 822 + OMA.S_oeis_a090680.A033677 822 :=
  ⟨823, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 822 :=
      A033677_gt_sq (n := 822) (g := 1) (by norm_num)
    omega⟩

lemma tbl_823 : ∃ p : ℕ, p.Prime ∧ 823 < p ∧ p < 823 + OMA.S_oeis_a090680.A033677 823 :=
  ⟨827, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 823 :=
      A033677_gt_sq (n := 823) (g := 4) (by norm_num)
    omega⟩

lemma tbl_824 : ∃ p : ℕ, p.Prime ∧ 824 < p ∧ p < 824 + OMA.S_oeis_a090680.A033677 824 :=
  ⟨827, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 824 :=
      A033677_gt_sq (n := 824) (g := 3) (by norm_num)
    omega⟩

lemma tbl_825 : ∃ p : ℕ, p.Prime ∧ 825 < p ∧ p < 825 + OMA.S_oeis_a090680.A033677 825 :=
  ⟨827, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 825 :=
      A033677_gt_sq (n := 825) (g := 2) (by norm_num)
    omega⟩

lemma tbl_826 : ∃ p : ℕ, p.Prime ∧ 826 < p ∧ p < 826 + OMA.S_oeis_a090680.A033677 826 :=
  ⟨827, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 826 :=
      A033677_gt_sq (n := 826) (g := 1) (by norm_num)
    omega⟩

lemma tbl_827 : ∃ p : ℕ, p.Prime ∧ 827 < p ∧ p < 827 + OMA.S_oeis_a090680.A033677 827 :=
  ⟨829, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 827 :=
      A033677_gt_sq (n := 827) (g := 2) (by norm_num)
    omega⟩

lemma tbl_828 : ∃ p : ℕ, p.Prime ∧ 828 < p ∧ p < 828 + OMA.S_oeis_a090680.A033677 828 :=
  ⟨829, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 828 :=
      A033677_gt_sq (n := 828) (g := 1) (by norm_num)
    omega⟩

lemma tbl_829 : ∃ p : ℕ, p.Prime ∧ 829 < p ∧ p < 829 + OMA.S_oeis_a090680.A033677 829 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 829 :=
      A033677_gt_sq (n := 829) (g := 10) (by norm_num)
    omega⟩

lemma tbl_830 : ∃ p : ℕ, p.Prime ∧ 830 < p ∧ p < 830 + OMA.S_oeis_a090680.A033677 830 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 830 :=
      A033677_gt_sq (n := 830) (g := 9) (by norm_num)
    omega⟩

lemma tbl_831 : ∃ p : ℕ, p.Prime ∧ 831 < p ∧ p < 831 + OMA.S_oeis_a090680.A033677 831 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 831 :=
      A033677_gt_sq (n := 831) (g := 8) (by norm_num)
    omega⟩

lemma tbl_832 : ∃ p : ℕ, p.Prime ∧ 832 < p ∧ p < 832 + OMA.S_oeis_a090680.A033677 832 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 832 :=
      A033677_gt_sq (n := 832) (g := 7) (by norm_num)
    omega⟩

lemma tbl_833 : ∃ p : ℕ, p.Prime ∧ 833 < p ∧ p < 833 + OMA.S_oeis_a090680.A033677 833 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 833 :=
      A033677_gt_sq (n := 833) (g := 6) (by norm_num)
    omega⟩

lemma tbl_834 : ∃ p : ℕ, p.Prime ∧ 834 < p ∧ p < 834 + OMA.S_oeis_a090680.A033677 834 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 834 :=
      A033677_gt_sq (n := 834) (g := 5) (by norm_num)
    omega⟩

lemma tbl_835 : ∃ p : ℕ, p.Prime ∧ 835 < p ∧ p < 835 + OMA.S_oeis_a090680.A033677 835 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 835 :=
      A033677_gt_sq (n := 835) (g := 4) (by norm_num)
    omega⟩

lemma tbl_836 : ∃ p : ℕ, p.Prime ∧ 836 < p ∧ p < 836 + OMA.S_oeis_a090680.A033677 836 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 836 :=
      A033677_gt_sq (n := 836) (g := 3) (by norm_num)
    omega⟩

lemma tbl_837 : ∃ p : ℕ, p.Prime ∧ 837 < p ∧ p < 837 + OMA.S_oeis_a090680.A033677 837 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 837 :=
      A033677_gt_sq (n := 837) (g := 2) (by norm_num)
    omega⟩

lemma tbl_838 : ∃ p : ℕ, p.Prime ∧ 838 < p ∧ p < 838 + OMA.S_oeis_a090680.A033677 838 :=
  ⟨839, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 838 :=
      A033677_gt_sq (n := 838) (g := 1) (by norm_num)
    omega⟩

lemma tbl_839 : ∃ p : ℕ, p.Prime ∧ 839 < p ∧ p < 839 + OMA.S_oeis_a090680.A033677 839 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 14 < OMA.S_oeis_a090680.A033677 839 :=
      A033677_gt_sq (n := 839) (g := 14) (by norm_num)
    omega⟩

lemma tbl_840 : ∃ p : ℕ, p.Prime ∧ 840 < p ∧ p < 840 + OMA.S_oeis_a090680.A033677 840 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 13 < OMA.S_oeis_a090680.A033677 840 :=
      A033677_gt_sq (n := 840) (g := 13) (by norm_num)
    omega⟩

lemma tbl_841 : ∃ p : ℕ, p.Prime ∧ 841 < p ∧ p < 841 + OMA.S_oeis_a090680.A033677 841 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 841 :=
      A033677_gt_sq (n := 841) (g := 12) (by norm_num)
    omega⟩

lemma tbl_842 : ∃ p : ℕ, p.Prime ∧ 842 < p ∧ p < 842 + OMA.S_oeis_a090680.A033677 842 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 842 :=
      A033677_gt_sq (n := 842) (g := 11) (by norm_num)
    omega⟩

lemma tbl_843 : ∃ p : ℕ, p.Prime ∧ 843 < p ∧ p < 843 + OMA.S_oeis_a090680.A033677 843 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 843 :=
      A033677_gt_sq (n := 843) (g := 10) (by norm_num)
    omega⟩

lemma tbl_844 : ∃ p : ℕ, p.Prime ∧ 844 < p ∧ p < 844 + OMA.S_oeis_a090680.A033677 844 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 844 :=
      A033677_gt_sq (n := 844) (g := 9) (by norm_num)
    omega⟩

lemma tbl_845 : ∃ p : ℕ, p.Prime ∧ 845 < p ∧ p < 845 + OMA.S_oeis_a090680.A033677 845 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 845 :=
      A033677_gt_sq (n := 845) (g := 8) (by norm_num)
    omega⟩

lemma tbl_846 : ∃ p : ℕ, p.Prime ∧ 846 < p ∧ p < 846 + OMA.S_oeis_a090680.A033677 846 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 846 :=
      A033677_gt_sq (n := 846) (g := 7) (by norm_num)
    omega⟩

lemma tbl_847 : ∃ p : ℕ, p.Prime ∧ 847 < p ∧ p < 847 + OMA.S_oeis_a090680.A033677 847 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 847 :=
      A033677_gt_sq (n := 847) (g := 6) (by norm_num)
    omega⟩

lemma tbl_848 : ∃ p : ℕ, p.Prime ∧ 848 < p ∧ p < 848 + OMA.S_oeis_a090680.A033677 848 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 848 :=
      A033677_gt_sq (n := 848) (g := 5) (by norm_num)
    omega⟩

lemma tbl_849 : ∃ p : ℕ, p.Prime ∧ 849 < p ∧ p < 849 + OMA.S_oeis_a090680.A033677 849 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 849 :=
      A033677_gt_sq (n := 849) (g := 4) (by norm_num)
    omega⟩

lemma tbl_850 : ∃ p : ℕ, p.Prime ∧ 850 < p ∧ p < 850 + OMA.S_oeis_a090680.A033677 850 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 850 :=
      A033677_gt_sq (n := 850) (g := 3) (by norm_num)
    omega⟩

lemma tbl_851 : ∃ p : ℕ, p.Prime ∧ 851 < p ∧ p < 851 + OMA.S_oeis_a090680.A033677 851 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 851 :=
      A033677_gt_sq (n := 851) (g := 2) (by norm_num)
    omega⟩

lemma tbl_852 : ∃ p : ℕ, p.Prime ∧ 852 < p ∧ p < 852 + OMA.S_oeis_a090680.A033677 852 :=
  ⟨853, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 852 :=
      A033677_gt_sq (n := 852) (g := 1) (by norm_num)
    omega⟩

lemma tbl_853 : ∃ p : ℕ, p.Prime ∧ 853 < p ∧ p < 853 + OMA.S_oeis_a090680.A033677 853 :=
  ⟨857, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 853 :=
      A033677_gt_sq (n := 853) (g := 4) (by norm_num)
    omega⟩

lemma tbl_854 : ∃ p : ℕ, p.Prime ∧ 854 < p ∧ p < 854 + OMA.S_oeis_a090680.A033677 854 :=
  ⟨857, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 854 :=
      A033677_gt_sq (n := 854) (g := 3) (by norm_num)
    omega⟩

lemma tbl_855 : ∃ p : ℕ, p.Prime ∧ 855 < p ∧ p < 855 + OMA.S_oeis_a090680.A033677 855 :=
  ⟨857, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 855 :=
      A033677_gt_sq (n := 855) (g := 2) (by norm_num)
    omega⟩

lemma tbl_856 : ∃ p : ℕ, p.Prime ∧ 856 < p ∧ p < 856 + OMA.S_oeis_a090680.A033677 856 :=
  ⟨857, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 856 :=
      A033677_gt_sq (n := 856) (g := 1) (by norm_num)
    omega⟩

lemma tbl_857 : ∃ p : ℕ, p.Prime ∧ 857 < p ∧ p < 857 + OMA.S_oeis_a090680.A033677 857 :=
  ⟨859, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 857 :=
      A033677_gt_sq (n := 857) (g := 2) (by norm_num)
    omega⟩

lemma tbl_858 : ∃ p : ℕ, p.Prime ∧ 858 < p ∧ p < 858 + OMA.S_oeis_a090680.A033677 858 :=
  ⟨859, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 858 :=
      A033677_gt_sq (n := 858) (g := 1) (by norm_num)
    omega⟩

lemma tbl_859 : ∃ p : ℕ, p.Prime ∧ 859 < p ∧ p < 859 + OMA.S_oeis_a090680.A033677 859 :=
  ⟨863, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 859 :=
      A033677_gt_sq (n := 859) (g := 4) (by norm_num)
    omega⟩

lemma tbl_860 : ∃ p : ℕ, p.Prime ∧ 860 < p ∧ p < 860 + OMA.S_oeis_a090680.A033677 860 :=
  ⟨863, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 860 :=
      A033677_gt_sq (n := 860) (g := 3) (by norm_num)
    omega⟩

lemma tbl_861 : ∃ p : ℕ, p.Prime ∧ 861 < p ∧ p < 861 + OMA.S_oeis_a090680.A033677 861 :=
  ⟨863, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 861 :=
      A033677_gt_sq (n := 861) (g := 2) (by norm_num)
    omega⟩

lemma tbl_862 : ∃ p : ℕ, p.Prime ∧ 862 < p ∧ p < 862 + OMA.S_oeis_a090680.A033677 862 :=
  ⟨863, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 862 :=
      A033677_gt_sq (n := 862) (g := 1) (by norm_num)
    omega⟩

lemma tbl_863 : ∃ p : ℕ, p.Prime ∧ 863 < p ∧ p < 863 + OMA.S_oeis_a090680.A033677 863 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 14 < OMA.S_oeis_a090680.A033677 863 :=
      A033677_gt_sq (n := 863) (g := 14) (by norm_num)
    omega⟩

lemma tbl_864 : ∃ p : ℕ, p.Prime ∧ 864 < p ∧ p < 864 + OMA.S_oeis_a090680.A033677 864 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 13 < OMA.S_oeis_a090680.A033677 864 :=
      A033677_gt_sq (n := 864) (g := 13) (by norm_num)
    omega⟩

lemma tbl_865 : ∃ p : ℕ, p.Prime ∧ 865 < p ∧ p < 865 + OMA.S_oeis_a090680.A033677 865 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 865 :=
      A033677_gt_sq (n := 865) (g := 12) (by norm_num)
    omega⟩

lemma tbl_866 : ∃ p : ℕ, p.Prime ∧ 866 < p ∧ p < 866 + OMA.S_oeis_a090680.A033677 866 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 866 :=
      A033677_gt_sq (n := 866) (g := 11) (by norm_num)
    omega⟩

lemma tbl_867 : ∃ p : ℕ, p.Prime ∧ 867 < p ∧ p < 867 + OMA.S_oeis_a090680.A033677 867 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 867 :=
      A033677_gt_sq (n := 867) (g := 10) (by norm_num)
    omega⟩

lemma tbl_868 : ∃ p : ℕ, p.Prime ∧ 868 < p ∧ p < 868 + OMA.S_oeis_a090680.A033677 868 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 868 :=
      A033677_gt_sq (n := 868) (g := 9) (by norm_num)
    omega⟩

lemma tbl_869 : ∃ p : ℕ, p.Prime ∧ 869 < p ∧ p < 869 + OMA.S_oeis_a090680.A033677 869 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 869 :=
      A033677_gt_sq (n := 869) (g := 8) (by norm_num)
    omega⟩

lemma tbl_870 : ∃ p : ℕ, p.Prime ∧ 870 < p ∧ p < 870 + OMA.S_oeis_a090680.A033677 870 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 870 :=
      A033677_gt_sq (n := 870) (g := 7) (by norm_num)
    omega⟩

lemma tbl_871 : ∃ p : ℕ, p.Prime ∧ 871 < p ∧ p < 871 + OMA.S_oeis_a090680.A033677 871 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 871 :=
      A033677_gt_sq (n := 871) (g := 6) (by norm_num)
    omega⟩

lemma tbl_872 : ∃ p : ℕ, p.Prime ∧ 872 < p ∧ p < 872 + OMA.S_oeis_a090680.A033677 872 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 872 :=
      A033677_gt_sq (n := 872) (g := 5) (by norm_num)
    omega⟩

lemma tbl_873 : ∃ p : ℕ, p.Prime ∧ 873 < p ∧ p < 873 + OMA.S_oeis_a090680.A033677 873 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 873 :=
      A033677_gt_sq (n := 873) (g := 4) (by norm_num)
    omega⟩

lemma tbl_874 : ∃ p : ℕ, p.Prime ∧ 874 < p ∧ p < 874 + OMA.S_oeis_a090680.A033677 874 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 874 :=
      A033677_gt_sq (n := 874) (g := 3) (by norm_num)
    omega⟩

lemma tbl_875 : ∃ p : ℕ, p.Prime ∧ 875 < p ∧ p < 875 + OMA.S_oeis_a090680.A033677 875 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 875 :=
      A033677_gt_sq (n := 875) (g := 2) (by norm_num)
    omega⟩

lemma tbl_876 : ∃ p : ℕ, p.Prime ∧ 876 < p ∧ p < 876 + OMA.S_oeis_a090680.A033677 876 :=
  ⟨877, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 876 :=
      A033677_gt_sq (n := 876) (g := 1) (by norm_num)
    omega⟩

lemma tbl_877 : ∃ p : ℕ, p.Prime ∧ 877 < p ∧ p < 877 + OMA.S_oeis_a090680.A033677 877 :=
  ⟨881, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 877 :=
      A033677_gt_sq (n := 877) (g := 4) (by norm_num)
    omega⟩

lemma tbl_878 : ∃ p : ℕ, p.Prime ∧ 878 < p ∧ p < 878 + OMA.S_oeis_a090680.A033677 878 :=
  ⟨881, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 878 :=
      A033677_gt_sq (n := 878) (g := 3) (by norm_num)
    omega⟩

lemma tbl_879 : ∃ p : ℕ, p.Prime ∧ 879 < p ∧ p < 879 + OMA.S_oeis_a090680.A033677 879 :=
  ⟨881, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 879 :=
      A033677_gt_sq (n := 879) (g := 2) (by norm_num)
    omega⟩

lemma tbl_880 : ∃ p : ℕ, p.Prime ∧ 880 < p ∧ p < 880 + OMA.S_oeis_a090680.A033677 880 :=
  ⟨881, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 880 :=
      A033677_gt_sq (n := 880) (g := 1) (by norm_num)
    omega⟩

lemma tbl_881 : ∃ p : ℕ, p.Prime ∧ 881 < p ∧ p < 881 + OMA.S_oeis_a090680.A033677 881 :=
  ⟨883, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 881 :=
      A033677_gt_sq (n := 881) (g := 2) (by norm_num)
    omega⟩

lemma tbl_882 : ∃ p : ℕ, p.Prime ∧ 882 < p ∧ p < 882 + OMA.S_oeis_a090680.A033677 882 :=
  ⟨883, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 882 :=
      A033677_gt_sq (n := 882) (g := 1) (by norm_num)
    omega⟩

lemma tbl_883 : ∃ p : ℕ, p.Prime ∧ 883 < p ∧ p < 883 + OMA.S_oeis_a090680.A033677 883 :=
  ⟨887, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 883 :=
      A033677_gt_sq (n := 883) (g := 4) (by norm_num)
    omega⟩

lemma tbl_884 : ∃ p : ℕ, p.Prime ∧ 884 < p ∧ p < 884 + OMA.S_oeis_a090680.A033677 884 :=
  ⟨887, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 884 :=
      A033677_gt_sq (n := 884) (g := 3) (by norm_num)
    omega⟩

lemma tbl_885 : ∃ p : ℕ, p.Prime ∧ 885 < p ∧ p < 885 + OMA.S_oeis_a090680.A033677 885 :=
  ⟨887, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 885 :=
      A033677_gt_sq (n := 885) (g := 2) (by norm_num)
    omega⟩

lemma tbl_886 : ∃ p : ℕ, p.Prime ∧ 886 < p ∧ p < 886 + OMA.S_oeis_a090680.A033677 886 :=
  ⟨887, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 886 :=
      A033677_gt_sq (n := 886) (g := 1) (by norm_num)
    omega⟩

lemma tbl_887 : ∃ p : ℕ, p.Prime ∧ 887 < p ∧ p < 887 + OMA.S_oeis_a090680.A033677 887 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 20 < OMA.S_oeis_a090680.A033677 887 :=
      A033677_gt_sq (n := 887) (g := 20) (by norm_num)
    omega⟩

lemma tbl_888 : ∃ p : ℕ, p.Prime ∧ 888 < p ∧ p < 888 + OMA.S_oeis_a090680.A033677 888 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 19 < OMA.S_oeis_a090680.A033677 888 :=
      A033677_gt_sq (n := 888) (g := 19) (by norm_num)
    omega⟩

lemma tbl_889 : ∃ p : ℕ, p.Prime ∧ 889 < p ∧ p < 889 + OMA.S_oeis_a090680.A033677 889 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 18 < OMA.S_oeis_a090680.A033677 889 :=
      A033677_gt_sq (n := 889) (g := 18) (by norm_num)
    omega⟩

lemma tbl_890 : ∃ p : ℕ, p.Prime ∧ 890 < p ∧ p < 890 + OMA.S_oeis_a090680.A033677 890 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 17 < OMA.S_oeis_a090680.A033677 890 :=
      A033677_gt_sq (n := 890) (g := 17) (by norm_num)
    omega⟩

lemma tbl_891 : ∃ p : ℕ, p.Prime ∧ 891 < p ∧ p < 891 + OMA.S_oeis_a090680.A033677 891 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 16 < OMA.S_oeis_a090680.A033677 891 :=
      A033677_gt_sq (n := 891) (g := 16) (by norm_num)
    omega⟩

lemma tbl_892 : ∃ p : ℕ, p.Prime ∧ 892 < p ∧ p < 892 + OMA.S_oeis_a090680.A033677 892 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 15 < OMA.S_oeis_a090680.A033677 892 :=
      A033677_gt_sq (n := 892) (g := 15) (by norm_num)
    omega⟩

lemma tbl_893 : ∃ p : ℕ, p.Prime ∧ 893 < p ∧ p < 893 + OMA.S_oeis_a090680.A033677 893 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 14 < OMA.S_oeis_a090680.A033677 893 :=
      A033677_gt_sq (n := 893) (g := 14) (by norm_num)
    omega⟩

lemma tbl_894 : ∃ p : ℕ, p.Prime ∧ 894 < p ∧ p < 894 + OMA.S_oeis_a090680.A033677 894 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 13 < OMA.S_oeis_a090680.A033677 894 :=
      A033677_gt_sq (n := 894) (g := 13) (by norm_num)
    omega⟩

lemma tbl_895 : ∃ p : ℕ, p.Prime ∧ 895 < p ∧ p < 895 + OMA.S_oeis_a090680.A033677 895 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 895 :=
      A033677_gt_sq (n := 895) (g := 12) (by norm_num)
    omega⟩

lemma tbl_896 : ∃ p : ℕ, p.Prime ∧ 896 < p ∧ p < 896 + OMA.S_oeis_a090680.A033677 896 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 896 :=
      A033677_gt_sq (n := 896) (g := 11) (by norm_num)
    omega⟩

lemma tbl_897 : ∃ p : ℕ, p.Prime ∧ 897 < p ∧ p < 897 + OMA.S_oeis_a090680.A033677 897 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 897 :=
      A033677_gt_sq (n := 897) (g := 10) (by norm_num)
    omega⟩

lemma tbl_898 : ∃ p : ℕ, p.Prime ∧ 898 < p ∧ p < 898 + OMA.S_oeis_a090680.A033677 898 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 898 :=
      A033677_gt_sq (n := 898) (g := 9) (by norm_num)
    omega⟩

lemma tbl_899 : ∃ p : ℕ, p.Prime ∧ 899 < p ∧ p < 899 + OMA.S_oeis_a090680.A033677 899 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 899 :=
      A033677_gt_sq (n := 899) (g := 8) (by norm_num)
    omega⟩

lemma tbl_900 : ∃ p : ℕ, p.Prime ∧ 900 < p ∧ p < 900 + OMA.S_oeis_a090680.A033677 900 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 900 :=
      A033677_gt_sq (n := 900) (g := 7) (by norm_num)
    omega⟩

lemma tbl_901 : ∃ p : ℕ, p.Prime ∧ 901 < p ∧ p < 901 + OMA.S_oeis_a090680.A033677 901 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 901 :=
      A033677_gt_sq (n := 901) (g := 6) (by norm_num)
    omega⟩

lemma tbl_902 : ∃ p : ℕ, p.Prime ∧ 902 < p ∧ p < 902 + OMA.S_oeis_a090680.A033677 902 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 902 :=
      A033677_gt_sq (n := 902) (g := 5) (by norm_num)
    omega⟩

lemma tbl_903 : ∃ p : ℕ, p.Prime ∧ 903 < p ∧ p < 903 + OMA.S_oeis_a090680.A033677 903 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 903 :=
      A033677_gt_sq (n := 903) (g := 4) (by norm_num)
    omega⟩

lemma tbl_904 : ∃ p : ℕ, p.Prime ∧ 904 < p ∧ p < 904 + OMA.S_oeis_a090680.A033677 904 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 904 :=
      A033677_gt_sq (n := 904) (g := 3) (by norm_num)
    omega⟩

lemma tbl_905 : ∃ p : ℕ, p.Prime ∧ 905 < p ∧ p < 905 + OMA.S_oeis_a090680.A033677 905 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 905 :=
      A033677_gt_sq (n := 905) (g := 2) (by norm_num)
    omega⟩

lemma tbl_906 : ∃ p : ℕ, p.Prime ∧ 906 < p ∧ p < 906 + OMA.S_oeis_a090680.A033677 906 :=
  ⟨907, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 906 :=
      A033677_gt_sq (n := 906) (g := 1) (by norm_num)
    omega⟩

lemma tbl_907 : ∃ p : ℕ, p.Prime ∧ 907 < p ∧ p < 907 + OMA.S_oeis_a090680.A033677 907 :=
  ⟨911, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 907 :=
      A033677_gt_sq (n := 907) (g := 4) (by norm_num)
    omega⟩

lemma tbl_908 : ∃ p : ℕ, p.Prime ∧ 908 < p ∧ p < 908 + OMA.S_oeis_a090680.A033677 908 :=
  ⟨911, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 908 :=
      A033677_gt_sq (n := 908) (g := 3) (by norm_num)
    omega⟩

lemma tbl_909 : ∃ p : ℕ, p.Prime ∧ 909 < p ∧ p < 909 + OMA.S_oeis_a090680.A033677 909 :=
  ⟨911, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 909 :=
      A033677_gt_sq (n := 909) (g := 2) (by norm_num)
    omega⟩

lemma tbl_910 : ∃ p : ℕ, p.Prime ∧ 910 < p ∧ p < 910 + OMA.S_oeis_a090680.A033677 910 :=
  ⟨911, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 910 :=
      A033677_gt_sq (n := 910) (g := 1) (by norm_num)
    omega⟩

lemma tbl_911 : ∃ p : ℕ, p.Prime ∧ 911 < p ∧ p < 911 + OMA.S_oeis_a090680.A033677 911 :=
  ⟨919, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 911 :=
      A033677_gt_sq (n := 911) (g := 8) (by norm_num)
    omega⟩

lemma tbl_912 : ∃ p : ℕ, p.Prime ∧ 912 < p ∧ p < 912 + OMA.S_oeis_a090680.A033677 912 :=
  ⟨919, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 912 :=
      A033677_gt_sq (n := 912) (g := 7) (by norm_num)
    omega⟩

lemma tbl_913 : ∃ p : ℕ, p.Prime ∧ 913 < p ∧ p < 913 + OMA.S_oeis_a090680.A033677 913 :=
  ⟨919, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 913 :=
      A033677_gt_sq (n := 913) (g := 6) (by norm_num)
    omega⟩

lemma tbl_914 : ∃ p : ℕ, p.Prime ∧ 914 < p ∧ p < 914 + OMA.S_oeis_a090680.A033677 914 :=
  ⟨919, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 914 :=
      A033677_gt_sq (n := 914) (g := 5) (by norm_num)
    omega⟩

lemma tbl_915 : ∃ p : ℕ, p.Prime ∧ 915 < p ∧ p < 915 + OMA.S_oeis_a090680.A033677 915 :=
  ⟨919, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 915 :=
      A033677_gt_sq (n := 915) (g := 4) (by norm_num)
    omega⟩

lemma tbl_916 : ∃ p : ℕ, p.Prime ∧ 916 < p ∧ p < 916 + OMA.S_oeis_a090680.A033677 916 :=
  ⟨919, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 916 :=
      A033677_gt_sq (n := 916) (g := 3) (by norm_num)
    omega⟩

lemma tbl_917 : ∃ p : ℕ, p.Prime ∧ 917 < p ∧ p < 917 + OMA.S_oeis_a090680.A033677 917 :=
  ⟨919, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 917 :=
      A033677_gt_sq (n := 917) (g := 2) (by norm_num)
    omega⟩

lemma tbl_918 : ∃ p : ℕ, p.Prime ∧ 918 < p ∧ p < 918 + OMA.S_oeis_a090680.A033677 918 :=
  ⟨919, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 918 :=
      A033677_gt_sq (n := 918) (g := 1) (by norm_num)
    omega⟩

lemma tbl_919 : ∃ p : ℕ, p.Prime ∧ 919 < p ∧ p < 919 + OMA.S_oeis_a090680.A033677 919 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 919 :=
      A033677_gt_sq (n := 919) (g := 10) (by norm_num)
    omega⟩

lemma tbl_920 : ∃ p : ℕ, p.Prime ∧ 920 < p ∧ p < 920 + OMA.S_oeis_a090680.A033677 920 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 920 :=
      A033677_gt_sq (n := 920) (g := 9) (by norm_num)
    omega⟩

lemma tbl_921 : ∃ p : ℕ, p.Prime ∧ 921 < p ∧ p < 921 + OMA.S_oeis_a090680.A033677 921 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 921 :=
      A033677_gt_sq (n := 921) (g := 8) (by norm_num)
    omega⟩

lemma tbl_922 : ∃ p : ℕ, p.Prime ∧ 922 < p ∧ p < 922 + OMA.S_oeis_a090680.A033677 922 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 922 :=
      A033677_gt_sq (n := 922) (g := 7) (by norm_num)
    omega⟩

lemma tbl_923 : ∃ p : ℕ, p.Prime ∧ 923 < p ∧ p < 923 + OMA.S_oeis_a090680.A033677 923 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 923 :=
      A033677_gt_sq (n := 923) (g := 6) (by norm_num)
    omega⟩

lemma tbl_924 : ∃ p : ℕ, p.Prime ∧ 924 < p ∧ p < 924 + OMA.S_oeis_a090680.A033677 924 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 924 :=
      A033677_gt_sq (n := 924) (g := 5) (by norm_num)
    omega⟩

lemma tbl_925 : ∃ p : ℕ, p.Prime ∧ 925 < p ∧ p < 925 + OMA.S_oeis_a090680.A033677 925 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 925 :=
      A033677_gt_sq (n := 925) (g := 4) (by norm_num)
    omega⟩

lemma tbl_926 : ∃ p : ℕ, p.Prime ∧ 926 < p ∧ p < 926 + OMA.S_oeis_a090680.A033677 926 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 926 :=
      A033677_gt_sq (n := 926) (g := 3) (by norm_num)
    omega⟩

lemma tbl_927 : ∃ p : ℕ, p.Prime ∧ 927 < p ∧ p < 927 + OMA.S_oeis_a090680.A033677 927 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 927 :=
      A033677_gt_sq (n := 927) (g := 2) (by norm_num)
    omega⟩

lemma tbl_928 : ∃ p : ℕ, p.Prime ∧ 928 < p ∧ p < 928 + OMA.S_oeis_a090680.A033677 928 :=
  ⟨929, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 928 :=
      A033677_gt_sq (n := 928) (g := 1) (by norm_num)
    omega⟩

lemma tbl_929 : ∃ p : ℕ, p.Prime ∧ 929 < p ∧ p < 929 + OMA.S_oeis_a090680.A033677 929 :=
  ⟨937, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 929 :=
      A033677_gt_sq (n := 929) (g := 8) (by norm_num)
    omega⟩

lemma tbl_930 : ∃ p : ℕ, p.Prime ∧ 930 < p ∧ p < 930 + OMA.S_oeis_a090680.A033677 930 :=
  ⟨937, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 930 :=
      A033677_gt_sq (n := 930) (g := 7) (by norm_num)
    omega⟩

lemma tbl_931 : ∃ p : ℕ, p.Prime ∧ 931 < p ∧ p < 931 + OMA.S_oeis_a090680.A033677 931 :=
  ⟨937, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 931 :=
      A033677_gt_sq (n := 931) (g := 6) (by norm_num)
    omega⟩

lemma tbl_932 : ∃ p : ℕ, p.Prime ∧ 932 < p ∧ p < 932 + OMA.S_oeis_a090680.A033677 932 :=
  ⟨937, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 932 :=
      A033677_gt_sq (n := 932) (g := 5) (by norm_num)
    omega⟩

lemma tbl_933 : ∃ p : ℕ, p.Prime ∧ 933 < p ∧ p < 933 + OMA.S_oeis_a090680.A033677 933 :=
  ⟨937, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 933 :=
      A033677_gt_sq (n := 933) (g := 4) (by norm_num)
    omega⟩

lemma tbl_934 : ∃ p : ℕ, p.Prime ∧ 934 < p ∧ p < 934 + OMA.S_oeis_a090680.A033677 934 :=
  ⟨937, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 934 :=
      A033677_gt_sq (n := 934) (g := 3) (by norm_num)
    omega⟩

lemma tbl_935 : ∃ p : ℕ, p.Prime ∧ 935 < p ∧ p < 935 + OMA.S_oeis_a090680.A033677 935 :=
  ⟨937, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 935 :=
      A033677_gt_sq (n := 935) (g := 2) (by norm_num)
    omega⟩

lemma tbl_936 : ∃ p : ℕ, p.Prime ∧ 936 < p ∧ p < 936 + OMA.S_oeis_a090680.A033677 936 :=
  ⟨937, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 936 :=
      A033677_gt_sq (n := 936) (g := 1) (by norm_num)
    omega⟩

lemma tbl_937 : ∃ p : ℕ, p.Prime ∧ 937 < p ∧ p < 937 + OMA.S_oeis_a090680.A033677 937 :=
  ⟨941, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 937 :=
      A033677_gt_sq (n := 937) (g := 4) (by norm_num)
    omega⟩

lemma tbl_938 : ∃ p : ℕ, p.Prime ∧ 938 < p ∧ p < 938 + OMA.S_oeis_a090680.A033677 938 :=
  ⟨941, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 938 :=
      A033677_gt_sq (n := 938) (g := 3) (by norm_num)
    omega⟩

lemma tbl_939 : ∃ p : ℕ, p.Prime ∧ 939 < p ∧ p < 939 + OMA.S_oeis_a090680.A033677 939 :=
  ⟨941, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 939 :=
      A033677_gt_sq (n := 939) (g := 2) (by norm_num)
    omega⟩

lemma tbl_940 : ∃ p : ℕ, p.Prime ∧ 940 < p ∧ p < 940 + OMA.S_oeis_a090680.A033677 940 :=
  ⟨941, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 940 :=
      A033677_gt_sq (n := 940) (g := 1) (by norm_num)
    omega⟩

lemma tbl_941 : ∃ p : ℕ, p.Prime ∧ 941 < p ∧ p < 941 + OMA.S_oeis_a090680.A033677 941 :=
  ⟨947, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 941 :=
      A033677_gt_sq (n := 941) (g := 6) (by norm_num)
    omega⟩

lemma tbl_942 : ∃ p : ℕ, p.Prime ∧ 942 < p ∧ p < 942 + OMA.S_oeis_a090680.A033677 942 :=
  ⟨947, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 942 :=
      A033677_gt_sq (n := 942) (g := 5) (by norm_num)
    omega⟩

lemma tbl_943 : ∃ p : ℕ, p.Prime ∧ 943 < p ∧ p < 943 + OMA.S_oeis_a090680.A033677 943 :=
  ⟨947, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 943 :=
      A033677_gt_sq (n := 943) (g := 4) (by norm_num)
    omega⟩

lemma tbl_944 : ∃ p : ℕ, p.Prime ∧ 944 < p ∧ p < 944 + OMA.S_oeis_a090680.A033677 944 :=
  ⟨947, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 944 :=
      A033677_gt_sq (n := 944) (g := 3) (by norm_num)
    omega⟩

lemma tbl_945 : ∃ p : ℕ, p.Prime ∧ 945 < p ∧ p < 945 + OMA.S_oeis_a090680.A033677 945 :=
  ⟨947, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 945 :=
      A033677_gt_sq (n := 945) (g := 2) (by norm_num)
    omega⟩

lemma tbl_946 : ∃ p : ℕ, p.Prime ∧ 946 < p ∧ p < 946 + OMA.S_oeis_a090680.A033677 946 :=
  ⟨947, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 946 :=
      A033677_gt_sq (n := 946) (g := 1) (by norm_num)
    omega⟩

lemma tbl_947 : ∃ p : ℕ, p.Prime ∧ 947 < p ∧ p < 947 + OMA.S_oeis_a090680.A033677 947 :=
  ⟨953, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 947 :=
      A033677_gt_sq (n := 947) (g := 6) (by norm_num)
    omega⟩

lemma tbl_948 : ∃ p : ℕ, p.Prime ∧ 948 < p ∧ p < 948 + OMA.S_oeis_a090680.A033677 948 :=
  ⟨953, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 948 :=
      A033677_gt_sq (n := 948) (g := 5) (by norm_num)
    omega⟩

lemma tbl_949 : ∃ p : ℕ, p.Prime ∧ 949 < p ∧ p < 949 + OMA.S_oeis_a090680.A033677 949 :=
  ⟨953, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 949 :=
      A033677_gt_sq (n := 949) (g := 4) (by norm_num)
    omega⟩

lemma tbl_950 : ∃ p : ℕ, p.Prime ∧ 950 < p ∧ p < 950 + OMA.S_oeis_a090680.A033677 950 :=
  ⟨953, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 950 :=
      A033677_gt_sq (n := 950) (g := 3) (by norm_num)
    omega⟩

lemma tbl_951 : ∃ p : ℕ, p.Prime ∧ 951 < p ∧ p < 951 + OMA.S_oeis_a090680.A033677 951 :=
  ⟨953, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 951 :=
      A033677_gt_sq (n := 951) (g := 2) (by norm_num)
    omega⟩

lemma tbl_952 : ∃ p : ℕ, p.Prime ∧ 952 < p ∧ p < 952 + OMA.S_oeis_a090680.A033677 952 :=
  ⟨953, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 952 :=
      A033677_gt_sq (n := 952) (g := 1) (by norm_num)
    omega⟩

lemma tbl_953 : ∃ p : ℕ, p.Prime ∧ 953 < p ∧ p < 953 + OMA.S_oeis_a090680.A033677 953 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 14 < OMA.S_oeis_a090680.A033677 953 :=
      A033677_gt_sq (n := 953) (g := 14) (by norm_num)
    omega⟩

lemma tbl_954 : ∃ p : ℕ, p.Prime ∧ 954 < p ∧ p < 954 + OMA.S_oeis_a090680.A033677 954 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 13 < OMA.S_oeis_a090680.A033677 954 :=
      A033677_gt_sq (n := 954) (g := 13) (by norm_num)
    omega⟩

lemma tbl_955 : ∃ p : ℕ, p.Prime ∧ 955 < p ∧ p < 955 + OMA.S_oeis_a090680.A033677 955 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 955 :=
      A033677_gt_sq (n := 955) (g := 12) (by norm_num)
    omega⟩

lemma tbl_956 : ∃ p : ℕ, p.Prime ∧ 956 < p ∧ p < 956 + OMA.S_oeis_a090680.A033677 956 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 956 :=
      A033677_gt_sq (n := 956) (g := 11) (by norm_num)
    omega⟩

lemma tbl_957 : ∃ p : ℕ, p.Prime ∧ 957 < p ∧ p < 957 + OMA.S_oeis_a090680.A033677 957 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 957 :=
      A033677_gt_sq (n := 957) (g := 10) (by norm_num)
    omega⟩

lemma tbl_958 : ∃ p : ℕ, p.Prime ∧ 958 < p ∧ p < 958 + OMA.S_oeis_a090680.A033677 958 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 958 :=
      A033677_gt_sq (n := 958) (g := 9) (by norm_num)
    omega⟩

lemma tbl_959 : ∃ p : ℕ, p.Prime ∧ 959 < p ∧ p < 959 + OMA.S_oeis_a090680.A033677 959 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 959 :=
      A033677_gt_sq (n := 959) (g := 8) (by norm_num)
    omega⟩

lemma tbl_960 : ∃ p : ℕ, p.Prime ∧ 960 < p ∧ p < 960 + OMA.S_oeis_a090680.A033677 960 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 960 :=
      A033677_gt_sq (n := 960) (g := 7) (by norm_num)
    omega⟩

lemma tbl_961 : ∃ p : ℕ, p.Prime ∧ 961 < p ∧ p < 961 + OMA.S_oeis_a090680.A033677 961 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 961 :=
      A033677_gt_sq (n := 961) (g := 6) (by norm_num)
    omega⟩

lemma tbl_962 : ∃ p : ℕ, p.Prime ∧ 962 < p ∧ p < 962 + OMA.S_oeis_a090680.A033677 962 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 962 :=
      A033677_gt_sq (n := 962) (g := 5) (by norm_num)
    omega⟩

lemma tbl_963 : ∃ p : ℕ, p.Prime ∧ 963 < p ∧ p < 963 + OMA.S_oeis_a090680.A033677 963 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 963 :=
      A033677_gt_sq (n := 963) (g := 4) (by norm_num)
    omega⟩

lemma tbl_964 : ∃ p : ℕ, p.Prime ∧ 964 < p ∧ p < 964 + OMA.S_oeis_a090680.A033677 964 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 964 :=
      A033677_gt_sq (n := 964) (g := 3) (by norm_num)
    omega⟩

lemma tbl_965 : ∃ p : ℕ, p.Prime ∧ 965 < p ∧ p < 965 + OMA.S_oeis_a090680.A033677 965 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 965 :=
      A033677_gt_sq (n := 965) (g := 2) (by norm_num)
    omega⟩

lemma tbl_966 : ∃ p : ℕ, p.Prime ∧ 966 < p ∧ p < 966 + OMA.S_oeis_a090680.A033677 966 :=
  ⟨967, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 966 :=
      A033677_gt_sq (n := 966) (g := 1) (by norm_num)
    omega⟩

lemma tbl_967 : ∃ p : ℕ, p.Prime ∧ 967 < p ∧ p < 967 + OMA.S_oeis_a090680.A033677 967 :=
  ⟨971, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 967 :=
      A033677_gt_sq (n := 967) (g := 4) (by norm_num)
    omega⟩

lemma tbl_968 : ∃ p : ℕ, p.Prime ∧ 968 < p ∧ p < 968 + OMA.S_oeis_a090680.A033677 968 :=
  ⟨971, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 968 :=
      A033677_gt_sq (n := 968) (g := 3) (by norm_num)
    omega⟩

lemma tbl_969 : ∃ p : ℕ, p.Prime ∧ 969 < p ∧ p < 969 + OMA.S_oeis_a090680.A033677 969 :=
  ⟨971, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 969 :=
      A033677_gt_sq (n := 969) (g := 2) (by norm_num)
    omega⟩

lemma tbl_970 : ∃ p : ℕ, p.Prime ∧ 970 < p ∧ p < 970 + OMA.S_oeis_a090680.A033677 970 :=
  ⟨971, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 970 :=
      A033677_gt_sq (n := 970) (g := 1) (by norm_num)
    omega⟩

lemma tbl_971 : ∃ p : ℕ, p.Prime ∧ 971 < p ∧ p < 971 + OMA.S_oeis_a090680.A033677 971 :=
  ⟨977, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 971 :=
      A033677_gt_sq (n := 971) (g := 6) (by norm_num)
    omega⟩

lemma tbl_972 : ∃ p : ℕ, p.Prime ∧ 972 < p ∧ p < 972 + OMA.S_oeis_a090680.A033677 972 :=
  ⟨977, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 972 :=
      A033677_gt_sq (n := 972) (g := 5) (by norm_num)
    omega⟩

lemma tbl_973 : ∃ p : ℕ, p.Prime ∧ 973 < p ∧ p < 973 + OMA.S_oeis_a090680.A033677 973 :=
  ⟨977, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 973 :=
      A033677_gt_sq (n := 973) (g := 4) (by norm_num)
    omega⟩

lemma tbl_974 : ∃ p : ℕ, p.Prime ∧ 974 < p ∧ p < 974 + OMA.S_oeis_a090680.A033677 974 :=
  ⟨977, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 974 :=
      A033677_gt_sq (n := 974) (g := 3) (by norm_num)
    omega⟩

lemma tbl_975 : ∃ p : ℕ, p.Prime ∧ 975 < p ∧ p < 975 + OMA.S_oeis_a090680.A033677 975 :=
  ⟨977, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 975 :=
      A033677_gt_sq (n := 975) (g := 2) (by norm_num)
    omega⟩

lemma tbl_976 : ∃ p : ℕ, p.Prime ∧ 976 < p ∧ p < 976 + OMA.S_oeis_a090680.A033677 976 :=
  ⟨977, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 976 :=
      A033677_gt_sq (n := 976) (g := 1) (by norm_num)
    omega⟩

lemma tbl_977 : ∃ p : ℕ, p.Prime ∧ 977 < p ∧ p < 977 + OMA.S_oeis_a090680.A033677 977 :=
  ⟨983, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 977 :=
      A033677_gt_sq (n := 977) (g := 6) (by norm_num)
    omega⟩

lemma tbl_978 : ∃ p : ℕ, p.Prime ∧ 978 < p ∧ p < 978 + OMA.S_oeis_a090680.A033677 978 :=
  ⟨983, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 978 :=
      A033677_gt_sq (n := 978) (g := 5) (by norm_num)
    omega⟩

lemma tbl_979 : ∃ p : ℕ, p.Prime ∧ 979 < p ∧ p < 979 + OMA.S_oeis_a090680.A033677 979 :=
  ⟨983, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 979 :=
      A033677_gt_sq (n := 979) (g := 4) (by norm_num)
    omega⟩

lemma tbl_980 : ∃ p : ℕ, p.Prime ∧ 980 < p ∧ p < 980 + OMA.S_oeis_a090680.A033677 980 :=
  ⟨983, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 980 :=
      A033677_gt_sq (n := 980) (g := 3) (by norm_num)
    omega⟩

lemma tbl_981 : ∃ p : ℕ, p.Prime ∧ 981 < p ∧ p < 981 + OMA.S_oeis_a090680.A033677 981 :=
  ⟨983, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 981 :=
      A033677_gt_sq (n := 981) (g := 2) (by norm_num)
    omega⟩

lemma tbl_982 : ∃ p : ℕ, p.Prime ∧ 982 < p ∧ p < 982 + OMA.S_oeis_a090680.A033677 982 :=
  ⟨983, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 982 :=
      A033677_gt_sq (n := 982) (g := 1) (by norm_num)
    omega⟩

lemma tbl_983 : ∃ p : ℕ, p.Prime ∧ 983 < p ∧ p < 983 + OMA.S_oeis_a090680.A033677 983 :=
  ⟨991, by norm_num, by norm_num, by
    have h : 8 < OMA.S_oeis_a090680.A033677 983 :=
      A033677_gt_sq (n := 983) (g := 8) (by norm_num)
    omega⟩

lemma tbl_984 : ∃ p : ℕ, p.Prime ∧ 984 < p ∧ p < 984 + OMA.S_oeis_a090680.A033677 984 :=
  ⟨991, by norm_num, by norm_num, by
    have h : 7 < OMA.S_oeis_a090680.A033677 984 :=
      A033677_gt_sq (n := 984) (g := 7) (by norm_num)
    omega⟩

lemma tbl_985 : ∃ p : ℕ, p.Prime ∧ 985 < p ∧ p < 985 + OMA.S_oeis_a090680.A033677 985 :=
  ⟨991, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 985 :=
      A033677_gt_sq (n := 985) (g := 6) (by norm_num)
    omega⟩

lemma tbl_986 : ∃ p : ℕ, p.Prime ∧ 986 < p ∧ p < 986 + OMA.S_oeis_a090680.A033677 986 :=
  ⟨991, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 986 :=
      A033677_gt_sq (n := 986) (g := 5) (by norm_num)
    omega⟩

lemma tbl_987 : ∃ p : ℕ, p.Prime ∧ 987 < p ∧ p < 987 + OMA.S_oeis_a090680.A033677 987 :=
  ⟨991, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 987 :=
      A033677_gt_sq (n := 987) (g := 4) (by norm_num)
    omega⟩

lemma tbl_988 : ∃ p : ℕ, p.Prime ∧ 988 < p ∧ p < 988 + OMA.S_oeis_a090680.A033677 988 :=
  ⟨991, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 988 :=
      A033677_gt_sq (n := 988) (g := 3) (by norm_num)
    omega⟩

lemma tbl_989 : ∃ p : ℕ, p.Prime ∧ 989 < p ∧ p < 989 + OMA.S_oeis_a090680.A033677 989 :=
  ⟨991, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 989 :=
      A033677_gt_sq (n := 989) (g := 2) (by norm_num)
    omega⟩

lemma tbl_990 : ∃ p : ℕ, p.Prime ∧ 990 < p ∧ p < 990 + OMA.S_oeis_a090680.A033677 990 :=
  ⟨991, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 990 :=
      A033677_gt_sq (n := 990) (g := 1) (by norm_num)
    omega⟩

lemma tbl_991 : ∃ p : ℕ, p.Prime ∧ 991 < p ∧ p < 991 + OMA.S_oeis_a090680.A033677 991 :=
  ⟨997, by norm_num, by norm_num, by
    have h : 6 < OMA.S_oeis_a090680.A033677 991 :=
      A033677_gt_sq (n := 991) (g := 6) (by norm_num)
    omega⟩

lemma tbl_992 : ∃ p : ℕ, p.Prime ∧ 992 < p ∧ p < 992 + OMA.S_oeis_a090680.A033677 992 :=
  ⟨997, by norm_num, by norm_num, by
    have h : 5 < OMA.S_oeis_a090680.A033677 992 :=
      A033677_gt_sq (n := 992) (g := 5) (by norm_num)
    omega⟩

lemma tbl_993 : ∃ p : ℕ, p.Prime ∧ 993 < p ∧ p < 993 + OMA.S_oeis_a090680.A033677 993 :=
  ⟨997, by norm_num, by norm_num, by
    have h : 4 < OMA.S_oeis_a090680.A033677 993 :=
      A033677_gt_sq (n := 993) (g := 4) (by norm_num)
    omega⟩

lemma tbl_994 : ∃ p : ℕ, p.Prime ∧ 994 < p ∧ p < 994 + OMA.S_oeis_a090680.A033677 994 :=
  ⟨997, by norm_num, by norm_num, by
    have h : 3 < OMA.S_oeis_a090680.A033677 994 :=
      A033677_gt_sq (n := 994) (g := 3) (by norm_num)
    omega⟩

lemma tbl_995 : ∃ p : ℕ, p.Prime ∧ 995 < p ∧ p < 995 + OMA.S_oeis_a090680.A033677 995 :=
  ⟨997, by norm_num, by norm_num, by
    have h : 2 < OMA.S_oeis_a090680.A033677 995 :=
      A033677_gt_sq (n := 995) (g := 2) (by norm_num)
    omega⟩

lemma tbl_996 : ∃ p : ℕ, p.Prime ∧ 996 < p ∧ p < 996 + OMA.S_oeis_a090680.A033677 996 :=
  ⟨997, by norm_num, by norm_num, by
    have h : 1 < OMA.S_oeis_a090680.A033677 996 :=
      A033677_gt_sq (n := 996) (g := 1) (by norm_num)
    omega⟩

lemma tbl_997 : ∃ p : ℕ, p.Prime ∧ 997 < p ∧ p < 997 + OMA.S_oeis_a090680.A033677 997 :=
  ⟨1009, by norm_num, by norm_num, by
    have h : 12 < OMA.S_oeis_a090680.A033677 997 :=
      A033677_gt_sq (n := 997) (g := 12) (by norm_num)
    omega⟩

lemma tbl_998 : ∃ p : ℕ, p.Prime ∧ 998 < p ∧ p < 998 + OMA.S_oeis_a090680.A033677 998 :=
  ⟨1009, by norm_num, by norm_num, by
    have h : 11 < OMA.S_oeis_a090680.A033677 998 :=
      A033677_gt_sq (n := 998) (g := 11) (by norm_num)
    omega⟩

lemma tbl_999 : ∃ p : ℕ, p.Prime ∧ 999 < p ∧ p < 999 + OMA.S_oeis_a090680.A033677 999 :=
  ⟨1009, by norm_num, by norm_num, by
    have h : 10 < OMA.S_oeis_a090680.A033677 999 :=
      A033677_gt_sq (n := 999) (g := 10) (by norm_num)
    omega⟩

lemma tbl_1000 : ∃ p : ℕ, p.Prime ∧ 1000 < p ∧ p < 1000 + OMA.S_oeis_a090680.A033677 1000 :=
  ⟨1009, by norm_num, by norm_num, by
    have h : 9 < OMA.S_oeis_a090680.A033677 1000 :=
      A033677_gt_sq (n := 1000) (g := 9) (by norm_num)
    omega⟩

lemma chunk_2_41 : ∀ n : ℕ, 2 ≤ n → n ≤ 41 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_2 | exact tbl_3 | exact tbl_4 | exact tbl_5 | exact tbl_6 | exact tbl_7 | exact tbl_8 | exact tbl_9 | exact tbl_10 | exact tbl_11 | exact tbl_12 | exact tbl_13 | exact tbl_14 | exact tbl_15 | exact tbl_16 | exact tbl_17 | exact tbl_18 | exact tbl_19 | exact tbl_20 | exact tbl_21 | exact tbl_22 | exact tbl_23 | exact tbl_24 | exact tbl_25 | exact tbl_26 | exact tbl_27 | exact tbl_28 | exact tbl_29 | exact tbl_30 | exact tbl_31 | exact tbl_32 | exact tbl_33 | exact tbl_34 | exact tbl_35 | exact tbl_36 | exact tbl_37 | exact tbl_38 | exact tbl_39 | exact tbl_40 | exact tbl_41)

lemma chunk_42_81 : ∀ n : ℕ, 42 ≤ n → n ≤ 81 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_42 | exact tbl_43 | exact tbl_44 | exact tbl_45 | exact tbl_46 | exact tbl_47 | exact tbl_48 | exact tbl_49 | exact tbl_50 | exact tbl_51 | exact tbl_52 | exact tbl_53 | exact tbl_54 | exact tbl_55 | exact tbl_56 | exact tbl_57 | exact tbl_58 | exact tbl_59 | exact tbl_60 | exact tbl_61 | exact tbl_62 | exact tbl_63 | exact tbl_64 | exact tbl_65 | exact tbl_66 | exact tbl_67 | exact tbl_68 | exact tbl_69 | exact tbl_70 | exact tbl_71 | exact tbl_72 | exact tbl_73 | exact tbl_74 | exact tbl_75 | exact tbl_76 | exact tbl_77 | exact tbl_78 | exact tbl_79 | exact tbl_80 | exact tbl_81)

lemma chunk_82_121 : ∀ n : ℕ, 82 ≤ n → n ≤ 121 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_82 | exact tbl_83 | exact tbl_84 | exact tbl_85 | exact tbl_86 | exact tbl_87 | exact tbl_88 | exact tbl_89 | exact tbl_90 | exact tbl_91 | exact tbl_92 | exact tbl_93 | exact tbl_94 | exact tbl_95 | exact tbl_96 | exact tbl_97 | exact tbl_98 | exact tbl_99 | exact tbl_100 | exact tbl_101 | exact tbl_102 | exact tbl_103 | exact tbl_104 | exact tbl_105 | exact tbl_106 | exact tbl_107 | exact tbl_108 | exact tbl_109 | exact tbl_110 | exact tbl_111 | exact tbl_112 | exact tbl_113 | exact tbl_114 | exact tbl_115 | exact tbl_116 | exact tbl_117 | exact tbl_118 | exact tbl_119 | exact tbl_120 | exact tbl_121)

lemma chunk_122_161 : ∀ n : ℕ, 122 ≤ n → n ≤ 161 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_122 | exact tbl_123 | exact tbl_124 | exact tbl_125 | exact tbl_126 | exact tbl_127 | exact tbl_128 | exact tbl_129 | exact tbl_130 | exact tbl_131 | exact tbl_132 | exact tbl_133 | exact tbl_134 | exact tbl_135 | exact tbl_136 | exact tbl_137 | exact tbl_138 | exact tbl_139 | exact tbl_140 | exact tbl_141 | exact tbl_142 | exact tbl_143 | exact tbl_144 | exact tbl_145 | exact tbl_146 | exact tbl_147 | exact tbl_148 | exact tbl_149 | exact tbl_150 | exact tbl_151 | exact tbl_152 | exact tbl_153 | exact tbl_154 | exact tbl_155 | exact tbl_156 | exact tbl_157 | exact tbl_158 | exact tbl_159 | exact tbl_160 | exact tbl_161)

lemma chunk_162_201 : ∀ n : ℕ, 162 ≤ n → n ≤ 201 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_162 | exact tbl_163 | exact tbl_164 | exact tbl_165 | exact tbl_166 | exact tbl_167 | exact tbl_168 | exact tbl_169 | exact tbl_170 | exact tbl_171 | exact tbl_172 | exact tbl_173 | exact tbl_174 | exact tbl_175 | exact tbl_176 | exact tbl_177 | exact tbl_178 | exact tbl_179 | exact tbl_180 | exact tbl_181 | exact tbl_182 | exact tbl_183 | exact tbl_184 | exact tbl_185 | exact tbl_186 | exact tbl_187 | exact tbl_188 | exact tbl_189 | exact tbl_190 | exact tbl_191 | exact tbl_192 | exact tbl_193 | exact tbl_194 | exact tbl_195 | exact tbl_196 | exact tbl_197 | exact tbl_198 | exact tbl_199 | exact tbl_200 | exact tbl_201)

lemma chunk_202_241 : ∀ n : ℕ, 202 ≤ n → n ≤ 241 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_202 | exact tbl_203 | exact tbl_204 | exact tbl_205 | exact tbl_206 | exact tbl_207 | exact tbl_208 | exact tbl_209 | exact tbl_210 | exact tbl_211 | exact tbl_212 | exact tbl_213 | exact tbl_214 | exact tbl_215 | exact tbl_216 | exact tbl_217 | exact tbl_218 | exact tbl_219 | exact tbl_220 | exact tbl_221 | exact tbl_222 | exact tbl_223 | exact tbl_224 | exact tbl_225 | exact tbl_226 | exact tbl_227 | exact tbl_228 | exact tbl_229 | exact tbl_230 | exact tbl_231 | exact tbl_232 | exact tbl_233 | exact tbl_234 | exact tbl_235 | exact tbl_236 | exact tbl_237 | exact tbl_238 | exact tbl_239 | exact tbl_240 | exact tbl_241)

lemma chunk_242_281 : ∀ n : ℕ, 242 ≤ n → n ≤ 281 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_242 | exact tbl_243 | exact tbl_244 | exact tbl_245 | exact tbl_246 | exact tbl_247 | exact tbl_248 | exact tbl_249 | exact tbl_250 | exact tbl_251 | exact tbl_252 | exact tbl_253 | exact tbl_254 | exact tbl_255 | exact tbl_256 | exact tbl_257 | exact tbl_258 | exact tbl_259 | exact tbl_260 | exact tbl_261 | exact tbl_262 | exact tbl_263 | exact tbl_264 | exact tbl_265 | exact tbl_266 | exact tbl_267 | exact tbl_268 | exact tbl_269 | exact tbl_270 | exact tbl_271 | exact tbl_272 | exact tbl_273 | exact tbl_274 | exact tbl_275 | exact tbl_276 | exact tbl_277 | exact tbl_278 | exact tbl_279 | exact tbl_280 | exact tbl_281)

lemma chunk_282_321 : ∀ n : ℕ, 282 ≤ n → n ≤ 321 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_282 | exact tbl_283 | exact tbl_284 | exact tbl_285 | exact tbl_286 | exact tbl_287 | exact tbl_288 | exact tbl_289 | exact tbl_290 | exact tbl_291 | exact tbl_292 | exact tbl_293 | exact tbl_294 | exact tbl_295 | exact tbl_296 | exact tbl_297 | exact tbl_298 | exact tbl_299 | exact tbl_300 | exact tbl_301 | exact tbl_302 | exact tbl_303 | exact tbl_304 | exact tbl_305 | exact tbl_306 | exact tbl_307 | exact tbl_308 | exact tbl_309 | exact tbl_310 | exact tbl_311 | exact tbl_312 | exact tbl_313 | exact tbl_314 | exact tbl_315 | exact tbl_316 | exact tbl_317 | exact tbl_318 | exact tbl_319 | exact tbl_320 | exact tbl_321)

lemma chunk_322_361 : ∀ n : ℕ, 322 ≤ n → n ≤ 361 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_322 | exact tbl_323 | exact tbl_324 | exact tbl_325 | exact tbl_326 | exact tbl_327 | exact tbl_328 | exact tbl_329 | exact tbl_330 | exact tbl_331 | exact tbl_332 | exact tbl_333 | exact tbl_334 | exact tbl_335 | exact tbl_336 | exact tbl_337 | exact tbl_338 | exact tbl_339 | exact tbl_340 | exact tbl_341 | exact tbl_342 | exact tbl_343 | exact tbl_344 | exact tbl_345 | exact tbl_346 | exact tbl_347 | exact tbl_348 | exact tbl_349 | exact tbl_350 | exact tbl_351 | exact tbl_352 | exact tbl_353 | exact tbl_354 | exact tbl_355 | exact tbl_356 | exact tbl_357 | exact tbl_358 | exact tbl_359 | exact tbl_360 | exact tbl_361)

lemma chunk_362_401 : ∀ n : ℕ, 362 ≤ n → n ≤ 401 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_362 | exact tbl_363 | exact tbl_364 | exact tbl_365 | exact tbl_366 | exact tbl_367 | exact tbl_368 | exact tbl_369 | exact tbl_370 | exact tbl_371 | exact tbl_372 | exact tbl_373 | exact tbl_374 | exact tbl_375 | exact tbl_376 | exact tbl_377 | exact tbl_378 | exact tbl_379 | exact tbl_380 | exact tbl_381 | exact tbl_382 | exact tbl_383 | exact tbl_384 | exact tbl_385 | exact tbl_386 | exact tbl_387 | exact tbl_388 | exact tbl_389 | exact tbl_390 | exact tbl_391 | exact tbl_392 | exact tbl_393 | exact tbl_394 | exact tbl_395 | exact tbl_396 | exact tbl_397 | exact tbl_398 | exact tbl_399 | exact tbl_400 | exact tbl_401)

lemma chunk_402_441 : ∀ n : ℕ, 402 ≤ n → n ≤ 441 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_402 | exact tbl_403 | exact tbl_404 | exact tbl_405 | exact tbl_406 | exact tbl_407 | exact tbl_408 | exact tbl_409 | exact tbl_410 | exact tbl_411 | exact tbl_412 | exact tbl_413 | exact tbl_414 | exact tbl_415 | exact tbl_416 | exact tbl_417 | exact tbl_418 | exact tbl_419 | exact tbl_420 | exact tbl_421 | exact tbl_422 | exact tbl_423 | exact tbl_424 | exact tbl_425 | exact tbl_426 | exact tbl_427 | exact tbl_428 | exact tbl_429 | exact tbl_430 | exact tbl_431 | exact tbl_432 | exact tbl_433 | exact tbl_434 | exact tbl_435 | exact tbl_436 | exact tbl_437 | exact tbl_438 | exact tbl_439 | exact tbl_440 | exact tbl_441)

lemma chunk_442_481 : ∀ n : ℕ, 442 ≤ n → n ≤ 481 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_442 | exact tbl_443 | exact tbl_444 | exact tbl_445 | exact tbl_446 | exact tbl_447 | exact tbl_448 | exact tbl_449 | exact tbl_450 | exact tbl_451 | exact tbl_452 | exact tbl_453 | exact tbl_454 | exact tbl_455 | exact tbl_456 | exact tbl_457 | exact tbl_458 | exact tbl_459 | exact tbl_460 | exact tbl_461 | exact tbl_462 | exact tbl_463 | exact tbl_464 | exact tbl_465 | exact tbl_466 | exact tbl_467 | exact tbl_468 | exact tbl_469 | exact tbl_470 | exact tbl_471 | exact tbl_472 | exact tbl_473 | exact tbl_474 | exact tbl_475 | exact tbl_476 | exact tbl_477 | exact tbl_478 | exact tbl_479 | exact tbl_480 | exact tbl_481)

lemma chunk_482_521 : ∀ n : ℕ, 482 ≤ n → n ≤ 521 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_482 | exact tbl_483 | exact tbl_484 | exact tbl_485 | exact tbl_486 | exact tbl_487 | exact tbl_488 | exact tbl_489 | exact tbl_490 | exact tbl_491 | exact tbl_492 | exact tbl_493 | exact tbl_494 | exact tbl_495 | exact tbl_496 | exact tbl_497 | exact tbl_498 | exact tbl_499 | exact tbl_500 | exact tbl_501 | exact tbl_502 | exact tbl_503 | exact tbl_504 | exact tbl_505 | exact tbl_506 | exact tbl_507 | exact tbl_508 | exact tbl_509 | exact tbl_510 | exact tbl_511 | exact tbl_512 | exact tbl_513 | exact tbl_514 | exact tbl_515 | exact tbl_516 | exact tbl_517 | exact tbl_518 | exact tbl_519 | exact tbl_520 | exact tbl_521)

lemma chunk_522_561 : ∀ n : ℕ, 522 ≤ n → n ≤ 561 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_522 | exact tbl_523 | exact tbl_524 | exact tbl_525 | exact tbl_526 | exact tbl_527 | exact tbl_528 | exact tbl_529 | exact tbl_530 | exact tbl_531 | exact tbl_532 | exact tbl_533 | exact tbl_534 | exact tbl_535 | exact tbl_536 | exact tbl_537 | exact tbl_538 | exact tbl_539 | exact tbl_540 | exact tbl_541 | exact tbl_542 | exact tbl_543 | exact tbl_544 | exact tbl_545 | exact tbl_546 | exact tbl_547 | exact tbl_548 | exact tbl_549 | exact tbl_550 | exact tbl_551 | exact tbl_552 | exact tbl_553 | exact tbl_554 | exact tbl_555 | exact tbl_556 | exact tbl_557 | exact tbl_558 | exact tbl_559 | exact tbl_560 | exact tbl_561)

lemma chunk_562_601 : ∀ n : ℕ, 562 ≤ n → n ≤ 601 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_562 | exact tbl_563 | exact tbl_564 | exact tbl_565 | exact tbl_566 | exact tbl_567 | exact tbl_568 | exact tbl_569 | exact tbl_570 | exact tbl_571 | exact tbl_572 | exact tbl_573 | exact tbl_574 | exact tbl_575 | exact tbl_576 | exact tbl_577 | exact tbl_578 | exact tbl_579 | exact tbl_580 | exact tbl_581 | exact tbl_582 | exact tbl_583 | exact tbl_584 | exact tbl_585 | exact tbl_586 | exact tbl_587 | exact tbl_588 | exact tbl_589 | exact tbl_590 | exact tbl_591 | exact tbl_592 | exact tbl_593 | exact tbl_594 | exact tbl_595 | exact tbl_596 | exact tbl_597 | exact tbl_598 | exact tbl_599 | exact tbl_600 | exact tbl_601)

lemma chunk_602_641 : ∀ n : ℕ, 602 ≤ n → n ≤ 641 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_602 | exact tbl_603 | exact tbl_604 | exact tbl_605 | exact tbl_606 | exact tbl_607 | exact tbl_608 | exact tbl_609 | exact tbl_610 | exact tbl_611 | exact tbl_612 | exact tbl_613 | exact tbl_614 | exact tbl_615 | exact tbl_616 | exact tbl_617 | exact tbl_618 | exact tbl_619 | exact tbl_620 | exact tbl_621 | exact tbl_622 | exact tbl_623 | exact tbl_624 | exact tbl_625 | exact tbl_626 | exact tbl_627 | exact tbl_628 | exact tbl_629 | exact tbl_630 | exact tbl_631 | exact tbl_632 | exact tbl_633 | exact tbl_634 | exact tbl_635 | exact tbl_636 | exact tbl_637 | exact tbl_638 | exact tbl_639 | exact tbl_640 | exact tbl_641)

lemma chunk_642_681 : ∀ n : ℕ, 642 ≤ n → n ≤ 681 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_642 | exact tbl_643 | exact tbl_644 | exact tbl_645 | exact tbl_646 | exact tbl_647 | exact tbl_648 | exact tbl_649 | exact tbl_650 | exact tbl_651 | exact tbl_652 | exact tbl_653 | exact tbl_654 | exact tbl_655 | exact tbl_656 | exact tbl_657 | exact tbl_658 | exact tbl_659 | exact tbl_660 | exact tbl_661 | exact tbl_662 | exact tbl_663 | exact tbl_664 | exact tbl_665 | exact tbl_666 | exact tbl_667 | exact tbl_668 | exact tbl_669 | exact tbl_670 | exact tbl_671 | exact tbl_672 | exact tbl_673 | exact tbl_674 | exact tbl_675 | exact tbl_676 | exact tbl_677 | exact tbl_678 | exact tbl_679 | exact tbl_680 | exact tbl_681)

lemma chunk_682_721 : ∀ n : ℕ, 682 ≤ n → n ≤ 721 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_682 | exact tbl_683 | exact tbl_684 | exact tbl_685 | exact tbl_686 | exact tbl_687 | exact tbl_688 | exact tbl_689 | exact tbl_690 | exact tbl_691 | exact tbl_692 | exact tbl_693 | exact tbl_694 | exact tbl_695 | exact tbl_696 | exact tbl_697 | exact tbl_698 | exact tbl_699 | exact tbl_700 | exact tbl_701 | exact tbl_702 | exact tbl_703 | exact tbl_704 | exact tbl_705 | exact tbl_706 | exact tbl_707 | exact tbl_708 | exact tbl_709 | exact tbl_710 | exact tbl_711 | exact tbl_712 | exact tbl_713 | exact tbl_714 | exact tbl_715 | exact tbl_716 | exact tbl_717 | exact tbl_718 | exact tbl_719 | exact tbl_720 | exact tbl_721)

lemma chunk_722_761 : ∀ n : ℕ, 722 ≤ n → n ≤ 761 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_722 | exact tbl_723 | exact tbl_724 | exact tbl_725 | exact tbl_726 | exact tbl_727 | exact tbl_728 | exact tbl_729 | exact tbl_730 | exact tbl_731 | exact tbl_732 | exact tbl_733 | exact tbl_734 | exact tbl_735 | exact tbl_736 | exact tbl_737 | exact tbl_738 | exact tbl_739 | exact tbl_740 | exact tbl_741 | exact tbl_742 | exact tbl_743 | exact tbl_744 | exact tbl_745 | exact tbl_746 | exact tbl_747 | exact tbl_748 | exact tbl_749 | exact tbl_750 | exact tbl_751 | exact tbl_752 | exact tbl_753 | exact tbl_754 | exact tbl_755 | exact tbl_756 | exact tbl_757 | exact tbl_758 | exact tbl_759 | exact tbl_760 | exact tbl_761)

lemma chunk_762_801 : ∀ n : ℕ, 762 ≤ n → n ≤ 801 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_762 | exact tbl_763 | exact tbl_764 | exact tbl_765 | exact tbl_766 | exact tbl_767 | exact tbl_768 | exact tbl_769 | exact tbl_770 | exact tbl_771 | exact tbl_772 | exact tbl_773 | exact tbl_774 | exact tbl_775 | exact tbl_776 | exact tbl_777 | exact tbl_778 | exact tbl_779 | exact tbl_780 | exact tbl_781 | exact tbl_782 | exact tbl_783 | exact tbl_784 | exact tbl_785 | exact tbl_786 | exact tbl_787 | exact tbl_788 | exact tbl_789 | exact tbl_790 | exact tbl_791 | exact tbl_792 | exact tbl_793 | exact tbl_794 | exact tbl_795 | exact tbl_796 | exact tbl_797 | exact tbl_798 | exact tbl_799 | exact tbl_800 | exact tbl_801)

lemma chunk_802_841 : ∀ n : ℕ, 802 ≤ n → n ≤ 841 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_802 | exact tbl_803 | exact tbl_804 | exact tbl_805 | exact tbl_806 | exact tbl_807 | exact tbl_808 | exact tbl_809 | exact tbl_810 | exact tbl_811 | exact tbl_812 | exact tbl_813 | exact tbl_814 | exact tbl_815 | exact tbl_816 | exact tbl_817 | exact tbl_818 | exact tbl_819 | exact tbl_820 | exact tbl_821 | exact tbl_822 | exact tbl_823 | exact tbl_824 | exact tbl_825 | exact tbl_826 | exact tbl_827 | exact tbl_828 | exact tbl_829 | exact tbl_830 | exact tbl_831 | exact tbl_832 | exact tbl_833 | exact tbl_834 | exact tbl_835 | exact tbl_836 | exact tbl_837 | exact tbl_838 | exact tbl_839 | exact tbl_840 | exact tbl_841)

lemma chunk_842_881 : ∀ n : ℕ, 842 ≤ n → n ≤ 881 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_842 | exact tbl_843 | exact tbl_844 | exact tbl_845 | exact tbl_846 | exact tbl_847 | exact tbl_848 | exact tbl_849 | exact tbl_850 | exact tbl_851 | exact tbl_852 | exact tbl_853 | exact tbl_854 | exact tbl_855 | exact tbl_856 | exact tbl_857 | exact tbl_858 | exact tbl_859 | exact tbl_860 | exact tbl_861 | exact tbl_862 | exact tbl_863 | exact tbl_864 | exact tbl_865 | exact tbl_866 | exact tbl_867 | exact tbl_868 | exact tbl_869 | exact tbl_870 | exact tbl_871 | exact tbl_872 | exact tbl_873 | exact tbl_874 | exact tbl_875 | exact tbl_876 | exact tbl_877 | exact tbl_878 | exact tbl_879 | exact tbl_880 | exact tbl_881)

lemma chunk_882_921 : ∀ n : ℕ, 882 ≤ n → n ≤ 921 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_882 | exact tbl_883 | exact tbl_884 | exact tbl_885 | exact tbl_886 | exact tbl_887 | exact tbl_888 | exact tbl_889 | exact tbl_890 | exact tbl_891 | exact tbl_892 | exact tbl_893 | exact tbl_894 | exact tbl_895 | exact tbl_896 | exact tbl_897 | exact tbl_898 | exact tbl_899 | exact tbl_900 | exact tbl_901 | exact tbl_902 | exact tbl_903 | exact tbl_904 | exact tbl_905 | exact tbl_906 | exact tbl_907 | exact tbl_908 | exact tbl_909 | exact tbl_910 | exact tbl_911 | exact tbl_912 | exact tbl_913 | exact tbl_914 | exact tbl_915 | exact tbl_916 | exact tbl_917 | exact tbl_918 | exact tbl_919 | exact tbl_920 | exact tbl_921)

lemma chunk_922_961 : ∀ n : ℕ, 922 ≤ n → n ≤ 961 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_922 | exact tbl_923 | exact tbl_924 | exact tbl_925 | exact tbl_926 | exact tbl_927 | exact tbl_928 | exact tbl_929 | exact tbl_930 | exact tbl_931 | exact tbl_932 | exact tbl_933 | exact tbl_934 | exact tbl_935 | exact tbl_936 | exact tbl_937 | exact tbl_938 | exact tbl_939 | exact tbl_940 | exact tbl_941 | exact tbl_942 | exact tbl_943 | exact tbl_944 | exact tbl_945 | exact tbl_946 | exact tbl_947 | exact tbl_948 | exact tbl_949 | exact tbl_950 | exact tbl_951 | exact tbl_952 | exact tbl_953 | exact tbl_954 | exact tbl_955 | exact tbl_956 | exact tbl_957 | exact tbl_958 | exact tbl_959 | exact tbl_960 | exact tbl_961)

lemma chunk_962_1000 : ∀ n : ℕ, 962 ≤ n → n ≤ 1000 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  interval_cases n <;> (first | exact tbl_962 | exact tbl_963 | exact tbl_964 | exact tbl_965 | exact tbl_966 | exact tbl_967 | exact tbl_968 | exact tbl_969 | exact tbl_970 | exact tbl_971 | exact tbl_972 | exact tbl_973 | exact tbl_974 | exact tbl_975 | exact tbl_976 | exact tbl_977 | exact tbl_978 | exact tbl_979 | exact tbl_980 | exact tbl_981 | exact tbl_982 | exact tbl_983 | exact tbl_984 | exact tbl_985 | exact tbl_986 | exact tbl_987 | exact tbl_988 | exact tbl_989 | exact tbl_990 | exact tbl_991 | exact tbl_992 | exact tbl_993 | exact tbl_994 | exact tbl_995 | exact tbl_996 | exact tbl_997 | exact tbl_998 | exact tbl_999 | exact tbl_1000)

lemma finite : ∀ n : ℕ, 2 ≤ n → n ≤ 1000 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n := by
  intro n h2 hN
  by_cases h : n ≤ 41
  · exact chunk_2_41 n h2 h
  by_cases h : n ≤ 81
  · exact chunk_42_81 n (by omega) h
  by_cases h : n ≤ 121
  · exact chunk_82_121 n (by omega) h
  by_cases h : n ≤ 161
  · exact chunk_122_161 n (by omega) h
  by_cases h : n ≤ 201
  · exact chunk_162_201 n (by omega) h
  by_cases h : n ≤ 241
  · exact chunk_202_241 n (by omega) h
  by_cases h : n ≤ 281
  · exact chunk_242_281 n (by omega) h
  by_cases h : n ≤ 321
  · exact chunk_282_321 n (by omega) h
  by_cases h : n ≤ 361
  · exact chunk_322_361 n (by omega) h
  by_cases h : n ≤ 401
  · exact chunk_362_401 n (by omega) h
  by_cases h : n ≤ 441
  · exact chunk_402_441 n (by omega) h
  by_cases h : n ≤ 481
  · exact chunk_442_481 n (by omega) h
  by_cases h : n ≤ 521
  · exact chunk_482_521 n (by omega) h
  by_cases h : n ≤ 561
  · exact chunk_522_561 n (by omega) h
  by_cases h : n ≤ 601
  · exact chunk_562_601 n (by omega) h
  by_cases h : n ≤ 641
  · exact chunk_602_641 n (by omega) h
  by_cases h : n ≤ 681
  · exact chunk_642_681 n (by omega) h
  by_cases h : n ≤ 721
  · exact chunk_682_721 n (by omega) h
  by_cases h : n ≤ 761
  · exact chunk_722_761 n (by omega) h
  by_cases h : n ≤ 801
  · exact chunk_762_801 n (by omega) h
  by_cases h : n ≤ 841
  · exact chunk_802_841 n (by omega) h
  by_cases h : n ≤ 881
  · exact chunk_842_881 n (by omega) h
  by_cases h : n ≤ 921
  · exact chunk_882_921 n (by omega) h
  by_cases h : n ≤ 961
  · exact chunk_922_961 n (by omega) h
  by_cases h : n ≤ 1000
  · exact chunk_962_1000 n (by omega) h
  exact chunk_962_1000 n (by omega) hN

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → Even n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ¬ Even n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + OMA.S_oeis_a090680.A033677 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090680.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 1000
  · exact finite n hn hN
  · have hN' : 1000 < n := by omega
    by_cases hp : n.Prime
    · exact prime_case hp
    · by_cases he : Even n
      · exact h1 n hN' he
      · exact h2 n hN' he

end OMA.R_oeis_a090680_R2
