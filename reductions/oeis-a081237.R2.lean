import OMAStatements.S_oeis_a081237
import Mathlib

/-!
Credit: @vick33, Codex. Source: https://oeis.org/A081237.
The merged R1 settles all nonsquarefree centres and all initial cases.
A distinct Goldbach pair centered on a prime divisor lifts after scaling,
unless it consumes a distinct prime of the cofactor. This leaves an explicit
sparse family in each of the two remaining signs.
-/

namespace OMA.R_oeis_a081237_R2

open ArithmeticFunction

/- The following finite and nonsquarefree lemmas and their assembly are
   from merged R1, upstream blob 83de5350f29965780c7b0c7728a04651ac374ae0.
   R2 files must import only their statement and Mathlib. -/
theorem muz (m d : ℕ) (hd : 2 ≤ d) (h : d * d ∣ m) : moebius m = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hs
  have hu := hs d h
  rw [Nat.isUnit_iff] at hu
  omega

theorem mu_mul (a b : ℕ) (h : Nat.Coprime a b) : moebius (a * b) = moebius a * moebius b :=
  ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h

theorem mu_1 : moebius 1 = 1 := ArithmeticFunction.moebius_apply_one

theorem mu_2 : moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_3 : moebius 3 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_4 : moebius 4 = 0 := muz 4 2 (by norm_num) (by norm_num)

theorem mu_5 : moebius 5 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_6 : moebius 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, mu_mul 2 3 (by norm_num), mu_2, mu_3] <;> norm_num

theorem mu_7 : moebius 7 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_8 : moebius 8 = 0 := muz 8 2 (by norm_num) (by norm_num)

theorem mu_9 : moebius 9 = 0 := muz 9 3 (by norm_num) (by norm_num)

theorem mu_10 : moebius 10 = 1 := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, mu_mul 2 5 (by norm_num), mu_2, mu_5] <;> norm_num

theorem mu_11 : moebius 11 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_12 : moebius 12 = 0 := muz 12 2 (by norm_num) (by norm_num)

theorem mu_13 : moebius 13 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_14 : moebius 14 = 1 := by
  rw [show (14 : ℕ) = 2 * 7 by norm_num, mu_mul 2 7 (by norm_num), mu_2, mu_7] <;> norm_num

theorem mu_15 : moebius 15 = 1 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num, mu_mul 3 5 (by norm_num), mu_3, mu_5] <;> norm_num

theorem mu_16 : moebius 16 = 0 := muz 16 2 (by norm_num) (by norm_num)

theorem mu_17 : moebius 17 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_18 : moebius 18 = 0 := muz 18 3 (by norm_num) (by norm_num)

theorem mu_19 : moebius 19 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_20 : moebius 20 = 0 := muz 20 2 (by norm_num) (by norm_num)

theorem mu_21 : moebius 21 = 1 := by
  rw [show (21 : ℕ) = 3 * 7 by norm_num, mu_mul 3 7 (by norm_num), mu_3, mu_7] <;> norm_num

theorem mu_22 : moebius 22 = 1 := by
  rw [show (22 : ℕ) = 2 * 11 by norm_num, mu_mul 2 11 (by norm_num), mu_2, mu_11] <;> norm_num

theorem mu_23 : moebius 23 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_24 : moebius 24 = 0 := muz 24 2 (by norm_num) (by norm_num)

theorem mu_25 : moebius 25 = 0 := muz 25 5 (by norm_num) (by norm_num)

theorem mu_26 : moebius 26 = 1 := by
  rw [show (26 : ℕ) = 2 * 13 by norm_num, mu_mul 2 13 (by norm_num), mu_2, mu_13] <;> norm_num

theorem mu_27 : moebius 27 = 0 := muz 27 3 (by norm_num) (by norm_num)

theorem mu_28 : moebius 28 = 0 := muz 28 2 (by norm_num) (by norm_num)

theorem mu_29 : moebius 29 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_30 : moebius 30 = -1 := by
  rw [show (30 : ℕ) = 2 * 15 by norm_num, mu_mul 2 15 (by norm_num), mu_2, mu_15] <;> norm_num

theorem mu_31 : moebius 31 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_32 : moebius 32 = 0 := muz 32 2 (by norm_num) (by norm_num)

theorem mu_33 : moebius 33 = 1 := by
  rw [show (33 : ℕ) = 3 * 11 by norm_num, mu_mul 3 11 (by norm_num), mu_3, mu_11] <;> norm_num

theorem mu_34 : moebius 34 = 1 := by
  rw [show (34 : ℕ) = 2 * 17 by norm_num, mu_mul 2 17 (by norm_num), mu_2, mu_17] <;> norm_num

theorem mu_35 : moebius 35 = 1 := by
  rw [show (35 : ℕ) = 5 * 7 by norm_num, mu_mul 5 7 (by norm_num), mu_5, mu_7] <;> norm_num

theorem mu_36 : moebius 36 = 0 := muz 36 2 (by norm_num) (by norm_num)

theorem mu_37 : moebius 37 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem mu_38 : moebius 38 = 1 := by
  rw [show (38 : ℕ) = 2 * 19 by norm_num, mu_mul 2 19 (by norm_num), mu_2, mu_19] <;> norm_num

theorem mu_39 : moebius 39 = 1 := by
  rw [show (39 : ℕ) = 3 * 13 by norm_num, mu_mul 3 13 (by norm_num), mu_3, mu_13] <;> norm_num

theorem mu_40 : moebius 40 = 0 := muz 40 2 (by norm_num) (by norm_num)

theorem mu_41 : moebius 41 = -1 := ArithmeticFunction.moebius_apply_prime (by norm_num)

theorem wit (n k a b : ℕ) (hk0 : 0 < k) (hkn : k < n) (ha2 : 2 ≤ a) (ha : a * a ∣ n - k)
    (hb2 : 2 ≤ b) (hb : b * b ∣ n + k) (hn0 : moebius n = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n - k) = moebius n ∧ moebius n = moebius (n + k) :=
  ⟨k, hk0, hkn, by rw [muz _ a ha2 ha, hn0], by rw [hn0, muz _ b hb2 hb]⟩

theorem nonsq (n : ℕ) (hn : 21 < n) (hsq : ¬ Squarefree n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n - k) = moebius n ∧ moebius n = moebius (n + k) := by
  have hn0 : moebius n = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
  by_cases h4 : 4 ∣ n
  · exact wit n 4 2 2 (by norm_num) (by omega) le_rfl (by omega) le_rfl (by omega) hn0
  by_cases h9 : 9 ∣ n
  · exact wit n 9 3 3 (by norm_num) (by omega) (by norm_num) (by omega) (by norm_num)
      (by omega) hn0
  have hd : ∃ d : ℕ, 2 ≤ d ∧ d * d ∣ n := by
    unfold Squarefree at hsq
    push_neg at hsq
    obtain ⟨d, hdd, hu⟩ := hsq
    rw [Nat.isUnit_iff] at hu
    refine ⟨d, ?_, hdd⟩
    by_contra hlt
    have hd0 : d = 0 := by omega
    subst hd0
    rw [zero_mul, zero_dvd_iff] at hdd
    omega
  obtain ⟨d, hd2, hdd⟩ := hd
  have hdpos : 0 < d * d := Nat.mul_pos (by omega) (by omega)
  by_cases hdn : d * d = n
  · have hodd : d % 2 = 1 := by
      by_contra hc
      apply h4
      obtain ⟨e, rfl⟩ : 2 ∣ d := by omega
      exact ⟨e * e, by rw [← hdn]; ring⟩
    have h3 : d % 3 ≠ 0 := by
      intro hc
      apply h9
      obtain ⟨e, rfl⟩ : 3 ∣ d := by omega
      exact ⟨e * e, by rw [← hdn]; ring⟩
    have e8 : n % 8 = 1 := by
      rw [← hdn, Nat.mul_mod]
      have hc : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
      rcases hc with hc | hc | hc | hc <;> rw [hc] <;> norm_num
    have e9 : n % 9 = 1 ∨ n % 9 = 4 ∨ n % 9 = 7 := by
      rw [← hdn, Nat.mul_mod]
      have hc : d % 9 = 1 ∨ d % 9 = 2 ∨ d % 9 = 4 ∨ d % 9 = 5 ∨ d % 9 = 7 ∨ d % 9 = 8 := by
        omega
      rcases hc with hc | hc | hc | hc | hc | hc <;> rw [hc] <;> norm_num
    rcases e9 with e9 | e9 | e9
    · exact wit n 17 2 3 (by norm_num) (by omega) le_rfl (by omega) (by norm_num) (by omega) hn0
    · exact wit n 5 2 3 (by norm_num) (by omega) le_rfl (by omega) (by norm_num) (by omega) hn0
    · by_cases h25 : n = 25
      · subst h25
        exact wit 25 7 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
          (by norm_num) hn0
      · exact wit n 29 2 3 (by norm_num) (by omega) le_rfl (by omega) (by norm_num) (by omega)
          hn0
  · have hle : d * d ≤ n := Nat.le_of_dvd (by omega) hdd
    exact wit n (d * d) d d hdpos (by omega) hd2 (by obtain ⟨c, hc⟩ := hdd; exact ⟨c - 1, by rw [hc, Nat.mul_sub_one]⟩) hd2
      (dvd_add hdd dvd_rfl) hn0

private theorem prior_reduction : (∀ n : ℕ, 21 < n → Squarefree n → moebius n = 1 →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n - k) = 1 ∧ moebius (n + k) = 1) → (∀ n : ℕ, 21 < n → Squarefree n → moebius n = -1 →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n - k) = -1 ∧ moebius (n + k) = -1) → type_of% @OMA.S_oeis_a081237.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, ht⟩
    by_cases hs : n ≤ 21
    · interval_cases n
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exfalso
        apply ht
        exact ⟨2, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · norm_num
      · exfalso
        apply ht
        exact ⟨4, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · exfalso
        apply ht
        exact ⟨4, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · norm_num
      · exfalso
        apply ht
        exact ⟨4, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · exfalso
        apply ht
        exact ⟨6, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · exfalso
        apply ht
        exact ⟨4, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · exfalso
        apply ht
        exact ⟨6, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · exfalso
        apply ht
        exact ⟨8, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · norm_num
      · exfalso
        apply ht
        exact ⟨4, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · exfalso
        apply ht
        exact ⟨6, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · exfalso
        apply ht
        exact ⟨2, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · exfalso
        apply ht
        exact ⟨12, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · exfalso
        apply ht
        exact ⟨4, by norm_num, by norm_num, by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41], by norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41]⟩
      · norm_num
    · exfalso
      apply ht
      have hs' : 21 < n := by omega
      by_cases hsq : Squarefree n
      · have hmu := ArithmeticFunction.moebius_apply_of_squarefree hsq
        rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with he | ho
        · rw [he.neg_one_pow] at hmu
          obtain ⟨k, hk0, hkn, ha, hb⟩ := h1 n hs' hsq hmu
          exact ⟨k, hk0, hkn, by rw [ha, hmu], by rw [hb, hmu]⟩
        · rw [ho.neg_one_pow] at hmu
          obtain ⟨k, hk0, hkn, ha, hb⟩ := h2 n hs' hsq hmu
          exact ⟨k, hk0, hkn, by rw [ha, hmu], by rw [hb, hmu]⟩
      · exact nonsq n hs' hsq
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨le_rfl, ?_⟩
      rintro ⟨k, hk0, hkn, -, -⟩
      omega
    · refine ⟨by norm_num, ?_⟩
      rintro ⟨k, hk0, hkn, ha, hb⟩
      interval_cases k <;> (revert ha hb; norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41])
    · refine ⟨by norm_num, ?_⟩
      rintro ⟨k, hk0, hkn, ha, hb⟩
      interval_cases k <;> (revert ha hb; norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41])
    · refine ⟨by norm_num, ?_⟩
      rintro ⟨k, hk0, hkn, ha, hb⟩
      interval_cases k <;> (revert ha hb; norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41])
    · refine ⟨by norm_num, ?_⟩
      rintro ⟨k, hk0, hkn, ha, hb⟩
      interval_cases k <;> (revert ha hb; norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41])
    · refine ⟨by norm_num, ?_⟩
      rintro ⟨k, hk0, hkn, ha, hb⟩
      interval_cases k <;> (revert ha hb; norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41])
    · refine ⟨by norm_num, ?_⟩
      rintro ⟨k, hk0, hkn, ha, hb⟩
      interval_cases k <;> (revert ha hb; norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41])
    · refine ⟨by norm_num, ?_⟩
      rintro ⟨k, hk0, hkn, ha, hb⟩
      interval_cases k <;> (revert ha hb; norm_num [mu_1, mu_2, mu_3, mu_4, mu_5, mu_6, mu_7, mu_8, mu_9, mu_10, mu_11, mu_12, mu_13, mu_14, mu_15, mu_16, mu_17, mu_18, mu_19, mu_20, mu_21, mu_22, mu_23, mu_24, mu_25, mu_26, mu_27, mu_28, mu_29, mu_30, mu_31, mu_32, mu_33, mu_34, mu_35, mu_36, mu_37, mu_38, mu_39, mu_40, mu_41])



theorem goldbach_lift_count {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hcp : d.Coprime p) :
    ((Finset.range p).filter (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤
    d.primeFactors.card + ((Finset.Ioo 0 (d*p)).filter (fun k =>
      moebius (d*p-k) = moebius (d*p) ∧ moebius (d*p) = moebius (d*p+k))).card := by
  classical
  let P := (Finset.range p).filter (fun q => q.Prime ∧ (2*p-q).Prime)
  let A := (Finset.Ioo 0 (d*p)).filter (fun k =>
    moebius (d*p-k) = moebius (d*p) ∧ moebius (d*p) = moebius (d*p+k))
  let good := fun q : ℕ => ¬q ∣ d ∧ ¬(2*p-q) ∣ d
  change P.card ≤ d.primeFactors.card + A.card
  have prop {q : ℕ} (h : q ∈ P) : q < p ∧ q.Prime ∧ (2*p-q).Prime := by
    obtain ⟨qr,h⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp qr,h⟩
  have countBad : (P.filter (fun q => ¬good q)).card ≤ d.primeFactors.card := by
    apply Finset.card_le_card_of_injOn (fun q => if q ∣ d then q else 2*p-q)
    · intro q hq
      obtain ⟨hP,hb⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq,hprime,hr⟩ := prop hP
      by_cases h : q ∣ d
      · simp [h,Nat.mem_primeFactors,hprime,hd.ne']
      · have hr' : 2*p-q ∣ d := by by_contra hn; exact hb ⟨h,hn⟩
        simpa [h,Nat.mem_primeFactors,hr,hd.ne'] using hr'
    · intro a ha b hb eq
      have ha' := (prop (Finset.mem_filter.mp ha).1).1
      have hb' := (prop (Finset.mem_filter.mp hb).1).1
      change (if a ∣ d then a else 2*p-a) = (if b ∣ d then b else 2*p-b) at eq
      split_ifs at eq <;> omega
  have countGood : (P.filter good).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun q => d*(p-q))
    · intro q hq
      obtain ⟨hP,hl⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq,hprime,hr⟩ := prop hP
      have hq0 := hprime.pos
      have hk0 := Nat.mul_pos hd (by omega : 0 < p-q)
      have hklt := (Nat.mul_lt_mul_left hd).mpr (by omega : p-q < p)
      have hlhs : d*p-d*(p-q) = d*q := by rw [← Nat.mul_sub]; congr 1; omega
      have hrhs : d*p+d*(p-q) = d*(2*p-q) := by rw [← Nat.mul_add]; congr 1; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk0,hklt⟩,?_⟩
      rw [hlhs,hrhs,isMultiplicative_moebius.map_mul_of_coprime hcp,
        isMultiplicative_moebius.map_mul_of_coprime (hprime.coprime_iff_not_dvd.mpr hl.1).symm,
        isMultiplicative_moebius.map_mul_of_coprime (hr.coprime_iff_not_dvd.mpr hl.2).symm,
        moebius_apply_prime hp,moebius_apply_prime hprime,moebius_apply_prime hr]
      exact ⟨rfl,rfl⟩
    · intro a ha b hb eq
      have ha' := (prop (Finset.mem_filter.mp ha).1).1
      have hb' := (prop (Finset.mem_filter.mp hb).1).1
      have := Nat.eq_of_mul_eq_mul_left hd eq
      omega
  have := Finset.card_filter_add_card_filter_not (s := P) good
  omega

/-- Only squarefree positive-sign centres at which every prime divisor has
    few distinct Goldbach pairs, relative to the cofactor, remain. -/
def H1 : Prop := ∀ n : ℕ, 21 < n → Squarefree n → moebius n = 1 →
  (∀ p ∈ n.primeFactors, ((Finset.range p).filter
    (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤ (n/p).primeFactors.card) →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = 1 ∧ moebius (n+k) = 1

/-- The same explicit arithmetic restriction on negative-sign centres. -/
def H2 : Prop := ∀ n : ℕ, 21 < n → Squarefree n → moebius n = -1 →
  (∀ p ∈ n.primeFactors, ((Finset.range p).filter
    (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤ (n/p).primeFactors.card) →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = -1 ∧ moebius (n+k) = -1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081237.main := by
  intro plus minus
  have narrow {n : ℕ} (hn : 21 < n) (hs : Squarefree n)
      (sgn : ℤ) (hm : moebius n = sgn)
      (tail : (∀ p ∈ n.primeFactors, ((Finset.range p).filter
        (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤ (n/p).primeFactors.card) →
        ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = sgn ∧ moebius (n+k) = sgn) :
      ∃ k : ℕ, 0 < k ∧ k < n ∧ moebius (n-k) = sgn ∧ moebius (n+k) = sgn := by
    classical
    by_cases h : ∀ p ∈ n.primeFactors, ((Finset.range p).filter
      (fun q => q.Prime ∧ (2*p-q).Prime)).card ≤ (n/p).primeFactors.card
    · exact tail h
    · push_neg at h
      obtain ⟨p,hp,large⟩ := h
      obtain ⟨hprime,hdvd,hn0⟩ := Nat.mem_primeFactors.mp hp
      have e := Nat.div_mul_cancel hdvd
      have hd : 0 < n/p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by
        simpa using Nat.le_of_dvd (by omega : 0<n) hdvd)
      have hsq : Squarefree ((n/p) * p) := by rw [e]; exact hs
      have hcp : (n/p).Coprime p := Nat.coprime_of_squarefree_mul hsq
      have hcount := goldbach_lift_count hd hprime hcp
      rw [e] at hcount
      have pos : 0 < ((Finset.Ioo 0 n).filter
        (fun k => moebius (n-k) = moebius n ∧ moebius n = moebius (n+k))).card := by omega
      obtain ⟨k,hk⟩ := Finset.card_pos.mp pos
      obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk0,hkn⟩ := Finset.mem_Ioo.mp hk
      exact ⟨k,hk0,hkn,he.1.trans hm,he.2.symm.trans hm⟩
  apply prior_reduction
  · intro n hn hs hm
    exact narrow hn hs 1 hm (plus n hn hs hm)
  · intro n hn hs hm
    exact narrow hn hs (-1) hm (minus n hn hs hm)

end OMA.R_oeis_a081237_R2
