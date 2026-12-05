import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-! The balance equation rules out an odd multiple of 424 as the exponent of 2. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
-- Credit: @asieke
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →     n.factorization 3 = 7 →     262 ≤ padicValNat 2 n →     padicValNat 2 n % 16 = 8 →     (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →     padicValNat 2 n % 848 = 424 →     (∀ k ∈ ({37, 41, 43, 47, 67, 71, 79, 89, 97, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 229, 233, 239, 257, 263, 271, 277, 317, 331, 353, 383, 397, 409, 419, 443, 449, 463, 479, 487} ∪       {503, 523, 547, 571, 607, 613, 641, 673, 701, 719, 751, 757, 769, 787, 821, 827, 857, 877, 881, 887, 907, 941, 971, 1013, 1091, 1151, 1163, 1193, 1213, 1223, 1229, 1237, 1283, 1289, 1303, 1319, 1321, 1427, 1453, 1471} ∪       {1483, 1499, 1511, 1553, 1559, 1567, 1571, 1583, 1621, 1627, 1657, 1667, 1693, 1721, 1733, 1741, 1759, 1777, 1787, 1789, 1831, 1871, 1873, 1879, 1907, 1913, 1933, 1951, 1993, 2003, 2063, 2081, 2089, 2099, 2129, 2137, 2207, 2243, 2269, 2281} ∪       {2293, 2297, 2309, 2311, 2339, 2347, 2371, 2381, 2393, 2399, 2411, 2417, 2423, 2459, 2467, 2473, 2477, 2531, 2539, 2549, 2551, 2591, 2621, 2677, 2683, 2687, 2699, 2719, 2729, 2741, 2753, 2777, 2789, 2791, 2801, 2819, 2879, 2909, 2917, 2969} ∪       {2999, 3011, 3023, 3083, 3109, 3119, 3127, 3167, 3181, 3187, 3203, 3233, 3251, 3313, 3323, 3331, 3359, 3391, 3413, 3457, 3461, 3467, 3469, 3491, 3517, 3539, 3541, 3581, 3583, 3607, 3617, 3677, 3691, 3697, 3721, 3727, 3779, 3793, 3797, 3803} ∪       {3821, 3833, 3847, 3881, 3943, 3947, 3989, 4027, 4051, 4073, 4093, 4133, 4231, 4241, 4261, 4273, 4289, 4349, 4397, 4409, 4463, 4481, 4513, 4591, 4597, 4621, 4637, 4639, 4657, 4679, 4721, 4723, 4733, 4799, 4801, 4831, 4931, 4937, 4969, 4973} ∪       {4987, 4999, 5023, 5081, 5099, 5147, 5167, 5209, 5233, 5237, 5261, 5273, 5309, 5329, 5333, 5347, 5351, 5353, 5387, 5399, 5407, 5413, 5507, 5519, 5563, 5623, 5651, 5653} : Finset ℕ),       padicValNat 2 n % (16 * k) ≠ 8 * k) →     padicValNat 2 n ≤ A  -- H2: a is bounded when a mod 848 <> 424.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1

namespace OMA.Class424

lemma prime_two_mod_three (k : ℕ) :
    k % 3 = 2 → ∃ q, Nat.Prime q ∧ q ∣ k ∧ q % 3 = 2 := by
  induction k using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp => exact fun h => ⟨p, hp, dvd_refl _, h⟩
  | mul a b ha hb =>
    intro h
    have hor : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at h
      by_contra! hn
      have h₁ : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have h₂ : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp_all
    rcases hor with h | h
    · obtain ⟨q, hp, hd, hr⟩ := ha h
      exact ⟨q, hp, hd.mul_right b, hr⟩
    · obtain ⟨q, hp, hd, hr⟩ := hb h
      exact ⟨q, hp, hd.mul_left a, hr⟩

lemma excludes_balance {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P) (hm : m % 848 = 424)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨step, root, _, _, _, _, base, _⟩ := facts hP hK E
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 424) hm
  have p547 := base 547 (by norm_num) (by decide) (by decide) (by decide)
  have p137 := step 137 (by norm_num) (by decide) (by decide) 547 p547 (by decide)
  have p23 := step 23 (by norm_num) (by decide) (by decide) 137 p137 (by decide)
  have p257 := root 257 (by norm_num) (by decide) (by decide)
    (dvd_trans (by decide +kernel : 257 ∣ 2 ^ 424 + 1) hd)
  have p43 := step 43 (by norm_num) (by decide) (by decide) 257 p257 (by decide)
  have p11 := step 11 (by norm_num) (by decide) (by decide) 43 p43 (by decide)
  have p1697 := root 1697 (by norm_num) (by decide) (by decide)
    (dvd_trans (by decide +kernel : 1697 ∣ 2 ^ 424 + 1) hd)
  have p283 := step 283 (by norm_num) (by decide) (by decide) 1697 p1697 (by decide)
  have p71 := step 71 (by norm_num) (by decide) (by decide) 283 p283 (by decide)
  let k : ℕ := (2 ^ 424 + 1) / (257 * 1697)
  obtain ⟨q, hprime, hqk, hmod⟩ := prime_two_mod_three k (by decide +kernel)
  have hk : k ∣ 2 ^ 424 + 1 := ⟨257 * 1697, by decide +kernel⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by decide +kernel : ¬ 2 ∣ k) hqk
  have hq3 : q ≠ 3 := by omega
  have hqP := root q hprime hq2 (by simpa using hq3) (hqk.trans (hk.trans hd))
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by simp⟩
  have b1 := bud_cons b0 p137 (by decide) (by decide : 3 ^ 1 ∣ 137 + 1)
  have b2 := bud_cons b1 p23 (by decide) (by decide : 3 ^ 1 ∣ 23 + 1)
  have b3 := bud_cons b2 p257 (by decide) (by decide : 3 ^ 1 ∣ 257 + 1)
  have b4 := bud_cons b3 p11 (by decide) (by decide : 3 ^ 1 ∣ 11 + 1)
  have b5 := bud_cons b4 p1697 (by decide) (by decide : 3 ^ 1 ∣ 1697 + 1)
  have b6 := bud_cons b5 p71 (by decide) (by decide : 3 ^ 2 ∣ 71 + 1)
  have hfresh : q ∉ ({71, 1697, 11, 257, 23, 137} : Finset ℕ) := by
    intro h
    have hnone : ∀ x ∈ ({71, 1697, 11, 257, 23, 137} : Finset ℕ), ¬ x ∣ k := by decide +kernel
    exact hnone q h hqk
  have b7 := bud_cons b6 hqP hfresh (by omega : 3 ^ 1 ∣ q + 1)
  exact budget_kernel3 hP h3P E b7.1 b7.2

end OMA.Class424

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ hm _
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun h₂ =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr h₂⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by decide) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  exact (OMA.Class424.excludes_balance hP (by simp) hm E).elim
