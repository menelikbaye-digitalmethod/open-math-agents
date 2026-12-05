import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- (5 is the only repeated odd prime, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, a >= 128, 15, 25, 27, 3, 5 do not divide a, and no prime 7..2237 divides a)
-- after extending the prime sieve to 8849: every prime q with 7 <= q <= 8849 that is not in the list S of H1
-- is shown not to divide a = padicValNat 2 n.  Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p;
-- 1 + 5^4 = 2 * 313 forces the simple primes 313, 157, 79.  For a = 2 mod 4 and q odd, q | a makes a an odd
-- multiple of 2q, so 2^(2q) + 1 divides 2^a + 1 (mod_of_dvd_two_mod_four, tpd: shared lemmas of the parents).
--
-- PROVED BELOW, no hypothesis needed:
--   y54_c<j>: no prime q of the following 533 divides a: the
--     533 primes from 2239 to 8849 (every prime in 2238..8849 not in S).
--   The chains start at the primes below 4.3 * 10^7 of 2^D + 1 (found by trial division, re-checked by divisibility
--   in Lean) and at the forced primes; odd primes other than 5 of p + 1 for a simple p are simple again; each chain
--   ends in a prime with two sources (231), a prime dividing both 2^D+1 and some p+1 (2), a square dividing some p+1 (297), 313 (from 1+5^4) dividing some p+1 (3).
--   All primes used are below 4.3 * 10^7 (norm_num checks them).  The comment on each case names the contradiction.
--   y54_c<j>: for q in a block of [2238, 8849], a prime q outside S is in that block's killed list (checked by
--     decide +kernel together with trial division by 2..94, which rules out composite q).
--   main: the parent's prime conditions give every prime up to 2237 outside S (the parent's lists, checked by
--     decide +kernel), the blocks give the rest up to 8849; then the case split.
--
-- S = the 238 primes up to 8849 with no chain closing with these small primes: 0 left open by the parent
--   (up to 2237) and 238 new ones in 2238..8849.
-- H1 (OPEN): as the parent (its prime lists in the shorter form: no prime 7..8849 outside S divides a), and some prime
--   7..8849 (necessarily one of S) divides a.
-- H2 (OPEN): as the parent, and no prime 7..8849 divides a: every odd prime factor of a exceeds 8849.
-- Each keeps all parent conditions. No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

-- H1: the parent family with the extended sieve, and a prime of S divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 8849 → q ∉ ([2267, 2287, 2357, 2381, 2411, 2473, 2477, 2521, 2543, 2557, 2579, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2963, 2971, 3011, 3019, 3041, 3083, 3181, 3217, 3251, 3257, 3271, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727, 3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4129, 4153, 4177, 4211, 4229, 4241, 4243, 4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903, 4909, 4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5227, 5231, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7151, 7211, 7219, 7229, 7243, 7253, 7309, 7321, 7349, 7433, 7489, 7499, 7517, 7529, 7561, 7591, 7607, 7691, 7699, 7757, 7759, 7817, 7823, 7841, 7873, 7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231, 8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8543, 8581, 8599, 8623, 8629, 8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 8849 ∧ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the parent family, and every odd prime factor of a exceeds 8849.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    ¬ 15 ∣ padicValNat 2 n →
    ¬ 25 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 8849 → ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.


set_option maxHeartbeats 40000000 in
theorem y54_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2238 ≤ q) (h2 : q < 2388)
    (hS : q ∉ ([2267, 2287, 2357, 2381] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2238 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [2267, 2287, 2357, 2381].elem k || [2239, 2243, 2251, 2269, 2273, 2281, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2371, 2377, 2383].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 4478) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4478 + 1: 3^2 | 626921+1.
      rw [show (2:ℕ) ^ 4478 = (2 ^ 200) ^ 22 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g626921 : 626921 ∈ P := S2 626921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 626921 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 626921 g626921 (by norm_num)
    · have hd := tpd (d := 4486) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4486 + 1: 3^2 | 1709+1.
      rw [show (2:ℕ) ^ 4486 = (2 ^ 200) ^ 22 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g71777 : 71777 ∈ P := S2 71777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 71777 (by norm_num))
      have g1709 : 1709 ∈ P := S1 1709 (by norm_num) (by norm_num) (hnz (by norm_num)) 71777 g71777 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1709 g1709 (by norm_num)
    · have hd := tpd (d := 4502) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4502 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 4502 = (2 ^ 200) ^ 22 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g837373 : 837373 ∈ P := S2 837373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 837373 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 837373 g837373 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 4538) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4538 + 1: 3 | 63533+1 and 3 | 10589+1.
      rw [show (2:ℕ) ^ 4538 = (2 ^ 200) ^ 22 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g63533 : 63533 ∈ P := S2 63533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 63533 (by norm_num))
      have g10589 : 10589 ∈ P := S1 10589 (by norm_num) (by norm_num) (hnz (by norm_num)) 63533 g63533 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 63533 g63533 10589 g10589 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4546) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4546 + 1: 3^2 | 593+1.
      rw [show (2:ℕ) ^ 4546 = (2 ^ 200) ^ 22 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g27277 : 27277 ∈ P := S2 27277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27277 (by norm_num))
      have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 27277 g27277 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 593 g593 (by norm_num)
    · have hd := tpd (d := 4562) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4562 + 1: 7 | 164233+1 and 7 | 11731+1.
      rw [show (2:ℕ) ^ 4562 = (2 ^ 200) ^ 22 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g164233 : 164233 ∈ P := S2 164233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 164233 (by norm_num))
      have g11731 : 11731 ∈ P := S1 11731 (by norm_num) (by norm_num) (hnz (by norm_num)) 164233 g164233 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 164233 g164233 11731 g11731 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4586) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4586 + 1: 3 | 9173+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 4586 = (2 ^ 200) ^ 22 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9173 : 9173 ∈ P := S2 9173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9173 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9173 g9173 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9173 g9173 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4594 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 4594 = (2 ^ 200) ^ 22 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g275641 : 275641 ∈ P := S2 275641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 275641 (by norm_num))
      have g283 : 283 ∈ P := S1 283 (by norm_num) (by norm_num) (hnz (by norm_num)) 275641 g275641 (by norm_num)
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 283 g283 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 4618) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4618 + 1: 3^2 | 32326001+1.
      rw [show (2:ℕ) ^ 4618 = (2 ^ 200) ^ 23 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32326001 : 32326001 ∈ P := S2 32326001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32326001 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32326001 g32326001 (by norm_num)
    · have hd := tpd (d := 4622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4622 + 1: 3^2 | 64709+1.
      rw [show (2:ℕ) ^ 4622 = (2 ^ 200) ^ 23 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g64709 : 64709 ∈ P := S2 64709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64709 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 64709 g64709 (by norm_num)
    · have hd := tpd (d := 4666) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4666 + 1: 3^2 | 251+1.
      rw [show (2:ℕ) ^ 4666 = (2 ^ 200) ^ 23 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g363949 : 363949 ∈ P := S2 363949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 363949 (by norm_num))
      have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 363949 g363949 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)
    · have hd := tpd (d := 4678) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4678 + 1: 7 | 28069+1 and 7 | 355529+1.
      rw [show (2:ℕ) ^ 4678 = (2 ^ 200) ^ 23 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28069 : 28069 ∈ P := S2 28069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28069 (by norm_num))
      have g355529 : 355529 ∈ P := S2 355529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 355529 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28069 g28069 355529 g355529 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4682) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4682 + 1: 3 | 1161137+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 4682 = (2 ^ 200) ^ 23 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1161137 : 1161137 ∈ P := S2 1161137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1161137 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161137 g1161137 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1161137 g1161137 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4694 + 1: 79 | 157+1 and 79 | 628997+1.
      rw [show (2:ℕ) ^ 4694 = (2 ^ 200) ^ 23 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g628997 : 628997 ∈ P := S2 628997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 628997 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 628997 g628997 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4702) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4702 + 1: 3 | 19936481+1 and 3 | 25391+1.
      rw [show (2:ℕ) ^ 4702 = (2 ^ 200) ^ 23 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19936481 : 19936481 ∈ P := S2 19936481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19936481 (by norm_num))
      have g253909 : 253909 ∈ P := S2 253909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 253909 (by norm_num))
      have g25391 : 25391 ∈ P := S1 25391 (by norm_num) (by norm_num) (hnz (by norm_num)) 253909 g253909 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19936481 g19936481 25391 g25391 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4742) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4742 + 1: 3^2 | 3509081+1.
      rw [show (2:ℕ) ^ 4742 = (2 ^ 200) ^ 23 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3509081 : 3509081 ∈ P := S2 3509081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3509081 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3509081 g3509081 (by norm_num)
    · have hd := tpd (d := 4754) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4754 + 1: 3 | 237701+1 and 3 | 173+1.
      rw [show (2:ℕ) ^ 4754 = (2 ^ 200) ^ 23 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g237701 : 237701 ∈ P := S2 237701 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 237701 (by norm_num))
      have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 237701 g237701 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 237701 g237701 173 g173 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4766) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4766 + 1: 3 | 9533+1 and 3 | 13135097+1.
      rw [show (2:ℕ) ^ 4766 = (2 ^ 200) ^ 23 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9533 : 9533 ∈ P := S2 9533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9533 (by norm_num))
      have g13135097 : 13135097 ∈ P := S2 13135097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13135097 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9533 g9533 13135097 g13135097 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2388 ≤ q) (h2 : q < 2538)
    (hS : q ∉ ([2411, 2473, 2477, 2521] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2388 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [2411, 2473, 2477, 2521].elem k || [2389, 2393, 2399, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2503, 2531].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 4778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4778 + 1: 3 | 47+1 and 3 | 1264259+1.
      rw [show (2:ℕ) ^ 4778 = (2 ^ 200) ^ 23 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28669 : 28669 ∈ P := S2 28669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28669 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 28669 g28669 (by norm_num)
      have g25285177 : 25285177 ∈ P := S2 25285177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25285177 (by norm_num))
      have g12642589 : 12642589 ∈ P := S1 12642589 (by norm_num) (by norm_num) (hnz (by norm_num)) 25285177 g25285177 (by norm_num)
      have g1264259 : 1264259 ∈ P := S1 1264259 (by norm_num) (by norm_num) (hnz (by norm_num)) 12642589 g12642589 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47 g47 1264259 g1264259 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4786) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4786 + 1: 3^2 | 20464937+1.
      rw [show (2:ℕ) ^ 4786 = (2 ^ 200) ^ 23 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20464937 : 20464937 ∈ P := S2 20464937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20464937 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20464937 g20464937 (by norm_num)
    · have hd := tpd (d := 4798) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4798 + 1: 3^2 | 2879+1.
      rw [show (2:ℕ) ^ 4798 = (2 ^ 200) ^ 23 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28789 : 28789 ∈ P := S2 28789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28789 (by norm_num))
      have g2879 : 2879 ∈ P := S1 2879 (by norm_num) (by norm_num) (hnz (by norm_num)) 28789 g28789 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2879 g2879 (by norm_num)
    · have hd := tpd (d := 4834) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4834 + 1: 313 | 1+5^4 and 313 | 87013+1.
      rw [show (2:ℕ) ^ 4834 = (2 ^ 200) ^ 24 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g87013 : 87013 ∈ P := S2 87013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 87013 (by norm_num))
      exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 87013 g87013 (by norm_num)
    · have hd := tpd (d := 4846) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4846 + 1: 7 | 4591+1 and 7 | 41+1.
      rw [show (2:ℕ) ^ 4846 = (2 ^ 200) ^ 24 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g174457 : 174457 ∈ P := S2 174457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174457 (by norm_num))
      have g4591 : 4591 ∈ P := S1 4591 (by norm_num) (by norm_num) (hnz (by norm_num)) 174457 g174457 (by norm_num)
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 4591 g4591 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4591 g4591 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4874) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4874 + 1: 7^2 | 643369+1.
      rw [show (2:ℕ) ^ 4874 = (2 ^ 200) ^ 24 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g643369 : 643369 ∈ P := S2 643369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 643369 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 643369 g643369 (by norm_num)
    · have hd := tpd (d := 4882) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4882 + 1: 3 | 11+1 and 3 | 911+1.
      rw [show (2:ℕ) ^ 4882 = (2 ^ 200) ^ 24 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g380797 : 380797 ∈ P := S2 380797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 380797 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 380797 g380797 (by norm_num)
      have g911 : 911 ∈ P := S1 911 (by norm_num) (by norm_num) (hnz (by norm_num)) 380797 g380797 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 911 g911 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4894) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4894 + 1: 3 | 254489+1 and 3 | 13556381+1.
      rw [show (2:ℕ) ^ 4894 = (2 ^ 200) ^ 24 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g254489 : 254489 ∈ P := S2 254489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 254489 (by norm_num))
      have g13556381 : 13556381 ∈ P := S2 13556381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13556381 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 254489 g254489 13556381 g13556381 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 4918) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4918 + 1: 147541 | 2^4918+1 and 147541 | 295081+1.
      rw [show (2:ℕ) ^ 4918 = (2 ^ 200) ^ 24 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g295081 : 295081 ∈ P := S2 295081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 295081 (by norm_num))
      exact S4 147541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 147541 (by norm_num)) 295081 g295081 (by norm_num)
    · have hd := tpd (d := 4934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^4934 + 1: 11^2 | 88813+1.
      rw [show (2:ℕ) ^ 4934 = (2 ^ 200) ^ 24 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g88813 : 88813 ∈ P := S2 88813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 88813 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 88813 g88813 (by norm_num)
    · have hd := tpd (d := 5006) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5006 + 1: 3 | 32448893+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 5006 = (2 ^ 200) ^ 25 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32448893 : 32448893 ∈ P := S2 32448893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32448893 (by norm_num))
      have g4835797 : 4835797 ∈ P := S2 4835797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4835797 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4835797 g4835797 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32448893 g32448893 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5062) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5062 + 1: 3^2 | 20249+1.
      rw [show (2:ℕ) ^ 5062 = (2 ^ 200) ^ 25 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20249 : 20249 ∈ P := S2 20249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20249 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20249 g20249 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2538 ≤ q) (h2 : q < 2688)
    (hS : q ∉ ([2543, 2557, 2579, 2591, 2621, 2657, 2659] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2538 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [2543, 2557, 2579, 2591, 2621, 2657, 2659].elem k || [2539, 2549, 2551, 2593, 2609, 2617, 2633, 2647, 2663, 2671, 2677, 2683, 2687].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 5078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5078 + 1: 3 | 101561+1 and 3 | 284369+1.
      rw [show (2:ℕ) ^ 5078 = (2 ^ 200) ^ 25 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g101561 : 101561 ∈ P := S2 101561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 101561 (by norm_num))
      have g284369 : 284369 ∈ P := S2 284369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 284369 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 101561 g101561 284369 g284369 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5098 + 1: 3^2 | 20393+1.
      rw [show (2:ℕ) ^ 5098 = (2 ^ 200) ^ 25 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20393 : 20393 ∈ P := S2 20393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20393 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20393 g20393 (by norm_num)
    · have hd := tpd (d := 5102) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5102 + 1: 3 | 530609+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 5102 = (2 ^ 200) ^ 25 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g530609 : 530609 ∈ P := S2 530609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 530609 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 530609 g530609 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 530609 g530609 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5186) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5186 + 1: 3^2 | 89+1.
      rw [show (2:ℕ) ^ 5186 = (2 ^ 200) ^ 25 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 25 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19115597 : 19115597 ∈ P := S2 19115597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19115597 (by norm_num))
      have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 19115597 g19115597 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
    · have hd := tpd (d := 5218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5218 + 1: 3^2 | 52181+1.
      rw [show (2:ℕ) ^ 5218 = (2 ^ 200) ^ 26 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g52181 : 52181 ∈ P := S2 52181 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52181 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 52181 g52181 (by norm_num)
    · have hd := tpd (d := 5234) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5234 + 1: 3^2 | 73277+1.
      rw [show (2:ℕ) ^ 5234 = (2 ^ 200) ^ 26 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g73277 : 73277 ∈ P := S2 73277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 73277 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 73277 g73277 (by norm_num)
    · have hd := tpd (d := 5266) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5266 + 1: 3 | 32059409+1 and 3 | 47+1.
      rw [show (2:ℕ) ^ 5266 = (2 ^ 200) ^ 26 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32059409 : 32059409 ∈ P := S2 32059409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32059409 (by norm_num))
      have g4202269 : 4202269 ∈ P := S2 4202269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4202269 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 4202269 g4202269 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32059409 g32059409 47 g47 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5294) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5294 + 1: 3 | 10589+1 and 3 | 353+1.
      rw [show (2:ℕ) ^ 5294 = (2 ^ 200) ^ 26 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10589 : 10589 ∈ P := S2 10589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10589 (by norm_num))
      have g353 : 353 ∈ P := S1 353 (by norm_num) (by norm_num) (hnz (by norm_num)) 10589 g10589 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10589 g10589 353 g353 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5326 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 5326 = (2 ^ 200) ^ 26 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g95869 : 95869 ∈ P := S2 95869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95869 (by norm_num))
      have g9587 : 9587 ∈ P := S1 9587 (by norm_num) (by norm_num) (hnz (by norm_num)) 95869 g95869 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 9587 g9587 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 5342) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5342 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 5342 = (2 ^ 200) ^ 26 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g42737 : 42737 ∈ P := S2 42737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 42737 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 42737 g42737 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 5354) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5354 + 1: 3^2 | 10709+1.
      rw [show (2:ℕ) ^ 5354 = (2 ^ 200) ^ 26 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10709 : 10709 ∈ P := S2 10709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10709 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10709 g10709 (by norm_num)
    · have hd := tpd (d := 5366) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5366 + 1: 3^2 | 30468149+1.
      rw [show (2:ℕ) ^ 5366 = (2 ^ 200) ^ 26 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30468149 : 30468149 ∈ P := S2 30468149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30468149 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30468149 g30468149 (by norm_num)
    · have hd := tpd (d := 5374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5374 + 1: 3^2 | 9468989+1.
      rw [show (2:ℕ) ^ 5374 = (2 ^ 200) ^ 26 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9468989 : 9468989 ∈ P := S2 9468989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9468989 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9468989 g9468989 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2688 ≤ q) (h2 : q < 2838)
    (hS : q ∉ ([2693, 2699, 2719, 2749, 2789, 2797, 2837] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2688 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [2693, 2699, 2719, 2749, 2789, 2797, 2837].elem k || [2689, 2707, 2711, 2713, 2729, 2731, 2741, 2753, 2767, 2777, 2791, 2801, 2803, 2819, 2833].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 5378) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5378 + 1: 157 | 313+1 and 157 | 548557+1.
      rw [show (2:ℕ) ^ 5378 = (2 ^ 200) ^ 26 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 26 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g548557 : 548557 ∈ P := S2 548557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 548557 (by norm_num))
      exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 548557 g548557 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5414) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5414 + 1: 3 | 11+1 and 3 | 131+1.
      rw [show (2:ℕ) ^ 5414 = (2 ^ 200) ^ 27 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g584713 : 584713 ∈ P := S2 584713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 584713 (by norm_num))
      have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 584713 g584713 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
      have g523 : 523 ∈ P := S1 523 (by norm_num) (by norm_num) (hnz (by norm_num)) 584713 g584713 (by norm_num)
      have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 523 g523 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 131 g131 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5422) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5422 + 1: 3 | 86753+1 and 3 | 379541+1.
      rw [show (2:ℕ) ^ 5422 = (2 ^ 200) ^ 27 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g86753 : 86753 ∈ P := S2 86753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86753 (by norm_num))
      have g379541 : 379541 ∈ P := S2 379541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 379541 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 86753 g86753 379541 g379541 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5426) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5426 + 1: 3^2 | 10853+1.
      rw [show (2:ℕ) ^ 5426 = (2 ^ 200) ^ 27 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10853 : 10853 ∈ P := S2 10853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10853 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10853 g10853 (by norm_num)
    · have hd := tpd (d := 5458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5458 + 1: 3 | 54581+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 5458 = (2 ^ 200) ^ 27 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g54581 : 54581 ∈ P := S2 54581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54581 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 54581 g54581 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54581 g54581 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5462) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5462 + 1: 3^2 | 305873+1.
      rw [show (2:ℕ) ^ 5462 = (2 ^ 200) ^ 27 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g305873 : 305873 ∈ P := S2 305873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305873 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 305873 g305873 (by norm_num)
    · have hd := tpd (d := 5482) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5482 + 1: 43 | 21929+1 and 43 | 4736449+1.
      rw [show (2:ℕ) ^ 5482 = (2 ^ 200) ^ 27 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g21929 : 21929 ∈ P := S2 21929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21929 (by norm_num))
      have g4736449 : 4736449 ∈ P := S2 4736449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4736449 (by norm_num))
      exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 21929 g21929 4736449 g4736449 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5506 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 5506 = (2 ^ 200) ^ 27 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g99109 : 99109 ∈ P := S2 99109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 99109 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 99109 g99109 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 5534) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5534 + 1: 3^2 | 11069+1.
      rw [show (2:ℕ) ^ 5534 = (2 ^ 200) ^ 27 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11069 : 11069 ∈ P := S2 11069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11069 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11069 g11069 (by norm_num)
    · have hd := tpd (d := 5554) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5554 + 1: 3^2 | 2288249+1.
      rw [show (2:ℕ) ^ 5554 = (2 ^ 200) ^ 27 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2288249 : 2288249 ∈ P := S2 2288249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2288249 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2288249 g2288249 (by norm_num)
    · have hd := tpd (d := 5582) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5582 + 1: 3 | 212117+1 and 3 | 14647169+1.
      rw [show (2:ℕ) ^ 5582 = (2 ^ 200) ^ 27 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 27 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g212117 : 212117 ∈ P := S2 212117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 212117 (by norm_num))
      have g14647169 : 14647169 ∈ P := S2 14647169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14647169 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 212117 g212117 14647169 g14647169 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5602) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5602 + 1: 3^2 | 22409+1.
      rw [show (2:ℕ) ^ 5602 = (2 ^ 200) ^ 28 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g22409 : 22409 ∈ P := S2 22409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22409 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22409 g22409 (by norm_num)
    · have hd := tpd (d := 5606) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5606 + 1: 3^2 | 11213+1.
      rw [show (2:ℕ) ^ 5606 = (2 ^ 200) ^ 28 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11213 : 11213 ∈ P := S2 11213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11213 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11213 g11213 (by norm_num)
    · have hd := tpd (d := 5638) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5638 + 1: 3 | 293177+1 and 3 | 131+1.
      rw [show (2:ℕ) ^ 5638 = (2 ^ 200) ^ 28 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g293177 : 293177 ∈ P := S2 293177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 293177 (by norm_num))
      have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 293177 g293177 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 293177 g293177 131 g131 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5666) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5666 + 1: 3^2 | 1511+1.
      rw [show (2:ℕ) ^ 5666 = (2 ^ 200) ^ 28 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g45329 : 45329 ∈ P := S2 45329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45329 (by norm_num))
      have g1511 : 1511 ∈ P := S1 1511 (by norm_num) (by norm_num) (hnz (by norm_num)) 45329 g45329 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1511 g1511 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2838 ≤ q) (h2 : q < 2988)
    (hS : q ∉ ([2843, 2897, 2963, 2971] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2838 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [2843, 2897, 2963, 2971].elem k || [2851, 2857, 2861, 2879, 2887, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2969].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 5702) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5702 + 1: 3 | 250889+1 and 3 | 8363+1.
      rw [show (2:ℕ) ^ 5702 = (2 ^ 200) ^ 28 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g250889 : 250889 ∈ P := S2 250889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 250889 (by norm_num))
      have g8363 : 8363 ∈ P := S1 8363 (by norm_num) (by norm_num) (hnz (by norm_num)) 250889 g250889 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 250889 g250889 8363 g8363 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5714) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5714 + 1: 11^2 | 1279937+1.
      rw [show (2:ℕ) ^ 5714 = (2 ^ 200) ^ 28 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1279937 : 1279937 ∈ P := S2 1279937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1279937 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1279937 g1279937 (by norm_num)
    · have hd := tpd (d := 5722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5722 + 1: 3^2 | 160217+1.
      rw [show (2:ℕ) ^ 5722 = (2 ^ 200) ^ 28 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g160217 : 160217 ∈ P := S2 160217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 160217 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 160217 g160217 (by norm_num)
    · have hd := tpd (d := 5758) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5758 + 1: 3^2 | 35814761+1.
      rw [show (2:ℕ) ^ 5758 = (2 ^ 200) ^ 28 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g35814761 : 35814761 ∈ P := S2 35814761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35814761 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 35814761 g35814761 (by norm_num)
    · have hd := tpd (d := 5774) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5774 + 1: 3^2 | 3406661+1.
      rw [show (2:ℕ) ^ 5774 = (2 ^ 200) ^ 28 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 28 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3406661 : 3406661 ∈ P := S2 3406661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3406661 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3406661 g3406661 (by norm_num)
    · have hd := tpd (d := 5806) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5806 + 1: 3 | 58061+1 and 3 | 9677+1.
      rw [show (2:ℕ) ^ 5806 = (2 ^ 200) ^ 29 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g58061 : 58061 ∈ P := S2 58061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58061 (by norm_num))
      have g9677 : 9677 ∈ P := S1 9677 (by norm_num) (by norm_num) (hnz (by norm_num)) 58061 g58061 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58061 g58061 9677 g9677 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5818) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5818 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 5818 = (2 ^ 200) ^ 29 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g209449 : 209449 ∈ P := S2 209449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 209449 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 209449 g209449 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 5834) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5834 + 1: 3^2 | 7001+1.
      rw [show (2:ℕ) ^ 5834 = (2 ^ 200) ^ 29 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g70009 : 70009 ∈ P := S2 70009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70009 (by norm_num))
      have g7001 : 7001 ∈ P := S1 7001 (by norm_num) (by norm_num) (hnz (by norm_num)) 70009 g70009 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7001 g7001 (by norm_num)
    · have hd := tpd (d := 5854) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5854 + 1: 3 | 617+1 and 3 | 137+1.
      rw [show (2:ℕ) ^ 5854 = (2 ^ 200) ^ 29 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6743809 : 6743809 ∈ P := S2 6743809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6743809 (by norm_num))
      have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 6743809 g6743809 (by norm_num)
      have g1093 : 1093 ∈ P := S1 1093 (by norm_num) (by norm_num) (hnz (by norm_num)) 6743809 g6743809 (by norm_num)
      have g547 : 547 ∈ P := S1 547 (by norm_num) (by norm_num) (hnz (by norm_num)) 1093 g1093 (by norm_num)
      have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 137 g137 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5878) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5878 + 1: 3^2 | 199853+1.
      rw [show (2:ℕ) ^ 5878 = (2 ^ 200) ^ 29 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g199853 : 199853 ∈ P := S2 199853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 199853 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 199853 g199853 (by norm_num)
    · have hd := tpd (d := 5906) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5906 + 1: 3 | 11813+1 and 3 | 16170629+1.
      rw [show (2:ℕ) ^ 5906 = (2 ^ 200) ^ 29 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11813 : 11813 ∈ P := S2 11813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11813 (by norm_num))
      have g16170629 : 16170629 ∈ P := S2 16170629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16170629 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11813 g11813 16170629 g16170629 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 5914) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5914 + 1: 3^2 | 4991417+1.
      rw [show (2:ℕ) ^ 5914 = (2 ^ 200) ^ 29 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4991417 : 4991417 ∈ P := S2 4991417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4991417 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4991417 g4991417 (by norm_num)
    · have hd := tpd (d := 5938) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5938 + 1: 3 | 23753+1 and 3 | 95009+1.
      rw [show (2:ℕ) ^ 5938 = (2 ^ 200) ^ 29 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g23753 : 23753 ∈ P := S2 23753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23753 (by norm_num))
      have g95009 : 95009 ∈ P := S2 95009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95009 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23753 g23753 95009 g95009 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 2988 ≤ q) (h2 : q < 3138)
    (hS : q ∉ ([3011, 3019, 3041, 3083] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 2988 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [3011, 3019, 3041, 3083].elem k || [2999, 3001, 3023, 3037, 3049, 3061, 3067, 3079, 3089, 3109, 3119, 3121, 3137].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 5998) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^5998 + 1: 19 | 12955681+1 and 19 | 1551083+1.
      rw [show (2:ℕ) ^ 5998 = (2 ^ 200) ^ 29 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 29 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12955681 : 12955681 ∈ P := S2 12955681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12955681 (by norm_num))
      have g15510829 : 15510829 ∈ P := S2 15510829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15510829 (by norm_num))
      have g1551083 : 1551083 ∈ P := S1 1551083 (by norm_num) (by norm_num) (hnz (by norm_num)) 15510829 g15510829 (by norm_num)
      exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12955681 g12955681 1551083 g1551083 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6002) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6002 + 1: 3^2 | 120041+1.
      rw [show (2:ℕ) ^ 6002 = (2 ^ 200) ^ 30 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g120041 : 120041 ∈ P := S2 120041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 120041 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 120041 g120041 (by norm_num)
    · have hd := tpd (d := 6046) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6046 + 1: 3 | 29021+1 and 3 | 173+1.
      rw [show (2:ℕ) ^ 6046 = (2 ^ 200) ^ 30 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g290209 : 290209 ∈ P := S2 290209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 290209 (by norm_num))
      have g29021 : 29021 ∈ P := S1 29021 (by norm_num) (by norm_num) (hnz (by norm_num)) 290209 g290209 (by norm_num)
      have g691 : 691 ∈ P := S1 691 (by norm_num) (by norm_num) (hnz (by norm_num)) 29021 g29021 (by norm_num)
      have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 691 g691 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29021 g29021 173 g173 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6074) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6074 + 1: 3^2 | 12149+1.
      rw [show (2:ℕ) ^ 6074 = (2 ^ 200) ^ 30 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12149 : 12149 ∈ P := S2 12149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12149 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12149 g12149 (by norm_num)
    · have hd := tpd (d := 6098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6098 + 1: 3^2 | 107+1.
      rw [show (2:ℕ) ^ 6098 = (2 ^ 200) ^ 30 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12197 : 12197 ∈ P := S2 12197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12197 (by norm_num))
      have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 12197 g12197 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)
    · have hd := tpd (d := 6122) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6122 + 1: 3^2 | 89+1.
      rw [show (2:ℕ) ^ 6122 = (2 ^ 200) ^ 30 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17264041 : 17264041 ∈ P := S2 17264041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17264041 (by norm_num))
      have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 17264041 g17264041 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 (by norm_num)
    · have hd := tpd (d := 6134) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6134 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 6134 = (2 ^ 200) ^ 30 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g73609 : 73609 ∈ P := S2 73609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 73609 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 73609 g73609 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 6158) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6158 + 1: 19^2 | 12279053+1.
      rw [show (2:ℕ) ^ 6158 = (2 ^ 200) ^ 30 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12279053 : 12279053 ∈ P := S2 12279053 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12279053 (by norm_num))
      exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 12279053 g12279053 (by norm_num)
    · have hd := tpd (d := 6178) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6178 + 1: 3 | 23+1 and 3 | 29+1.
      rw [show (2:ℕ) ^ 6178 = (2 ^ 200) ^ 30 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 30 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17273689 : 17273689 ∈ P := S2 17273689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17273689 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 17273689 g17273689 (by norm_num)
      have g10729 : 10729 ∈ P := S1 10729 (by norm_num) (by norm_num) (hnz (by norm_num)) 17273689 g17273689 (by norm_num)
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 10729 g10729 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 29 g29 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6218 + 1: 3^2 | 12437+1.
      rw [show (2:ℕ) ^ 6218 = (2 ^ 200) ^ 31 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12437 : 12437 ∈ P := S2 12437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12437 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12437 g12437 (by norm_num)
    · have hd := tpd (d := 6238) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6238 + 1: 7 | 74857+1 and 7 | 5347+1.
      rw [show (2:ℕ) ^ 6238 = (2 ^ 200) ^ 31 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g74857 : 74857 ∈ P := S2 74857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 74857 (by norm_num))
      have g5347 : 5347 ∈ P := S1 5347 (by norm_num) (by norm_num) (hnz (by norm_num)) 74857 g74857 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 74857 g74857 5347 g5347 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6242 + 1: 3 | 162293+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 6242 = (2 ^ 200) ^ 31 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g162293 : 162293 ∈ P := S2 162293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 162293 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 162293 g162293 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 162293 g162293 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6274) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6274 + 1: 3 | 25097+1 and 3 | 47+1.
      rw [show (2:ℕ) ^ 6274 = (2 ^ 200) ^ 31 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g25097 : 25097 ∈ P := S2 25097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25097 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 25097 g25097 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 25097 g25097 47 g47 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 3138 ≤ q) (h2 : q < 3288)
    (hS : q ∉ ([3181, 3217, 3251, 3257, 3271] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 3138 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [3181, 3217, 3251, 3257, 3271].elem k || [3163, 3167, 3169, 3187, 3191, 3203, 3209, 3221, 3229, 3253, 3259].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 6326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6326 + 1: 3^2 | 12653+1.
      rw [show (2:ℕ) ^ 6326 = (2 ^ 200) ^ 31 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12653 : 12653 ∈ P := S2 12653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12653 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12653 g12653 (by norm_num)
    · have hd := tpd (d := 6334) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6334 + 1: 3^2 | 633401+1.
      rw [show (2:ℕ) ^ 6334 = (2 ^ 200) ^ 31 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g633401 : 633401 ∈ P := S2 633401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 633401 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 633401 g633401 (by norm_num)
    · have hd := tpd (d := 6338) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6338 + 1: 3 | 126761+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 6338 = (2 ^ 200) ^ 31 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g126761 : 126761 ∈ P := S2 126761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 126761 (by norm_num))
      have g571 : 571 ∈ P := S1 571 (by norm_num) (by norm_num) (hnz (by norm_num)) 126761 g126761 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 571 g571 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 126761 g126761 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6374 + 1: 3^2 | 50993+1.
      rw [show (2:ℕ) ^ 6374 = (2 ^ 200) ^ 31 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g50993 : 50993 ∈ P := S2 50993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50993 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 50993 g50993 (by norm_num)
    · have hd := tpd (d := 6382) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6382 + 1: 19 | 976447+1 and 19 | 37+1.
      rw [show (2:ℕ) ^ 6382 = (2 ^ 200) ^ 31 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 31 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1952893 : 1952893 ∈ P := S2 1952893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1952893 (by norm_num))
      have g976447 : 976447 ∈ P := S1 976447 (by norm_num) (by norm_num) (hnz (by norm_num)) 1952893 g1952893 (by norm_num)
      have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 976447 g976447 (by norm_num)
      have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
      exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 976447 g976447 37 g37 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6406) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6406 + 1: 3 | 9557753+1 and 3 | 149+1.
      rw [show (2:ℕ) ^ 6406 = (2 ^ 200) ^ 32 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9557753 : 9557753 ∈ P := S2 9557753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9557753 (by norm_num))
      have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 9557753 g9557753 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9557753 g9557753 149 g149 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6418 + 1: 7^2 | 97+1.
      rw [show (2:ℕ) ^ 6418 = (2 ^ 200) ^ 32 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g77017 : 77017 ∈ P := S2 77017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 77017 (by norm_num))
      have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 77017 g77017 (by norm_num)
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (by norm_num)
    · have hd := tpd (d := 6442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6442 + 1: 3 | 1185329+1 and 3 | 59+1.
      rw [show (2:ℕ) ^ 6442 = (2 ^ 200) ^ 32 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1185329 : 1185329 ∈ P := S2 1185329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1185329 (by norm_num))
      have g3246769 : 3246769 ∈ P := S2 3246769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3246769 (by norm_num))
      have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 3246769 g3246769 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1185329 g1185329 59 g59 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6458 + 1: 3 | 12917+1 and 3 | 2153+1.
      rw [show (2:ℕ) ^ 6458 = (2 ^ 200) ^ 32 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12917 : 12917 ∈ P := S2 12917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12917 (by norm_num))
      have g2153 : 2153 ∈ P := S1 2153 (by norm_num) (by norm_num) (hnz (by norm_num)) 12917 g12917 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12917 g12917 2153 g2153 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6506 + 1: 3 | 1145057+1 and 3 | 47711+1.
      rw [show (2:ℕ) ^ 6506 = (2 ^ 200) ^ 32 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1145057 : 1145057 ∈ P := S2 1145057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1145057 (by norm_num))
      have g190843 : 190843 ∈ P := S1 190843 (by norm_num) (by norm_num) (hnz (by norm_num)) 1145057 g1145057 (by norm_num)
      have g47711 : 47711 ∈ P := S1 47711 (by norm_num) (by norm_num) (hnz (by norm_num)) 190843 g190843 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1145057 g1145057 47711 g47711 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6518) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6518 + 1: 3 | 13037+1 and 3 | 2555057+1.
      rw [show (2:ℕ) ^ 6518 = (2 ^ 200) ^ 32 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13037 : 13037 ∈ P := S2 13037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13037 (by norm_num))
      have g2555057 : 2555057 ∈ P := S2 2555057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2555057 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13037 g13037 2555057 g2555057 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 3288 ≤ q) (h2 : q < 3438)
    (hS : q ∉ ([3323, 3361, 3373, 3389, 3433] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 3288 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [3323, 3361, 3373, 3389, 3433].elem k || [3299, 3301, 3307, 3313, 3319, 3329, 3331, 3343, 3347, 3359, 3371, 3391, 3407, 3413].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 6598) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6598 + 1: 3^2 | 53+1.
      rw [show (2:ℕ) ^ 6598 = (2 ^ 200) ^ 32 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 32 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g26393 : 26393 ∈ P := S2 26393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26393 (by norm_num))
      have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 26393 g26393 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
    · have hd := tpd (d := 6602) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6602 + 1: 3 | 1914581+1 and 3 | 319097+1.
      rw [show (2:ℕ) ^ 6602 = (2 ^ 200) ^ 33 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1914581 : 1914581 ∈ P := S2 1914581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1914581 (by norm_num))
      have g319097 : 319097 ∈ P := S1 319097 (by norm_num) (by norm_num) (hnz (by norm_num)) 1914581 g1914581 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1914581 g1914581 319097 g319097 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6614) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6614 + 1: 3^2 | 13229+1.
      rw [show (2:ℕ) ^ 6614 = (2 ^ 200) ^ 33 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13229 : 13229 ∈ P := S2 13229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13229 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13229 g13229 (by norm_num)
    · have hd := tpd (d := 6626) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6626 + 1: 7^2 | 7672909+1.
      rw [show (2:ℕ) ^ 6626 = (2 ^ 200) ^ 33 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7672909 : 7672909 ∈ P := S2 7672909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7672909 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 7672909 g7672909 (by norm_num)
    · have hd := tpd (d := 6638) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6638 + 1: 7 | 39829+1 and 7 | 132761+1.
      rw [show (2:ℕ) ^ 6638 = (2 ^ 200) ^ 33 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g39829 : 39829 ∈ P := S2 39829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39829 (by norm_num))
      have g132761 : 132761 ∈ P := S2 132761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132761 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 39829 g39829 132761 g132761 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6658) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6658 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 6658 = (2 ^ 200) ^ 33 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g25846357 : 25846357 ∈ P := S2 25846357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25846357 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 25846357 g25846357 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 6662) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6662 + 1: 3^2 | 1252457+1.
      rw [show (2:ℕ) ^ 6662 = (2 ^ 200) ^ 33 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1252457 : 1252457 ∈ P := S2 1252457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1252457 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1252457 g1252457 (by norm_num)
    · have hd := tpd (d := 6686) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6686 + 1: 3^2 | 521+1.
      rw [show (2:ℕ) ^ 6686 = (2 ^ 200) ^ 33 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g80233 : 80233 ∈ P := S2 80233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80233 (by norm_num))
      have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 80233 g80233 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    · have hd := tpd (d := 6694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6694 + 1: 3 | 59+1 and 3 | 389+1.
      rw [show (2:ℕ) ^ 6694 = (2 ^ 200) ^ 33 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g321313 : 321313 ∈ P := S2 321313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 321313 (by norm_num))
      have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 321313 g321313 (by norm_num)
      have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 321313 g321313 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 389 g389 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6718) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6718 + 1: 3^2 | 16230689+1.
      rw [show (2:ℕ) ^ 6718 = (2 ^ 200) ^ 33 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g16230689 : 16230689 ∈ P := S2 16230689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16230689 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16230689 g16230689 (by norm_num)
    · have hd := tpd (d := 6742) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6742 + 1: 3^2 | 2534993+1.
      rw [show (2:ℕ) ^ 6742 = (2 ^ 200) ^ 33 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2534993 : 2534993 ∈ P := S2 2534993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2534993 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2534993 g2534993 (by norm_num)
    · have hd := tpd (d := 6782) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6782 + 1: 7 | 1057993+1 and 7 | 75571+1.
      rw [show (2:ℕ) ^ 6782 = (2 ^ 200) ^ 33 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 33 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1057993 : 1057993 ∈ P := S2 1057993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1057993 (by norm_num))
      have g75571 : 75571 ∈ P := S1 75571 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057993 g1057993 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1057993 g1057993 75571 g75571 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6814) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6814 + 1: 3^2 | 2071457+1.
      rw [show (2:ℕ) ^ 6814 = (2 ^ 200) ^ 34 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2071457 : 2071457 ∈ P := S2 2071457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2071457 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2071457 g2071457 (by norm_num)
    · have hd := tpd (d := 6826) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6826 + 1: 79 | 157+1 and 79 | 2662141+1.
      rw [show (2:ℕ) ^ 6826 = (2 ^ 200) ^ 34 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g2662141 : 2662141 ∈ P := S2 2662141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2662141 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 2662141 g2662141 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 3438 ≤ q) (h2 : q < 3588)
    (hS : q ∉ ([3511, 3533, 3557, 3571] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 3438 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [3511, 3533, 3557, 3571].elem k || [3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3517, 3527, 3529, 3539, 3541, 3547, 3559, 3581, 3583].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 6898) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6898 + 1: 3^2 | 4139+1.
      rw [show (2:ℕ) ^ 6898 = (2 ^ 200) ^ 34 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g41389 : 41389 ∈ P := S2 41389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41389 (by norm_num))
      have g4139 : 4139 ∈ P := S1 4139 (by norm_num) (by norm_num) (hnz (by norm_num)) 41389 g41389 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4139 g4139 (by norm_num)
    · have hd := tpd (d := 6914) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6914 + 1: 3 | 13829+1 and 3 | 461+1.
      rw [show (2:ℕ) ^ 6914 = (2 ^ 200) ^ 34 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13829 : 13829 ∈ P := S2 13829 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13829 (by norm_num))
      have g461 : 461 ∈ P := S1 461 (by norm_num) (by norm_num) (hnz (by norm_num)) 13829 g13829 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13829 g13829 461 g461 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6922) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6922 + 1: 3 | 27689+1 and 3 | 1772033+1.
      rw [show (2:ℕ) ^ 6922 = (2 ^ 200) ^ 34 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g27689 : 27689 ∈ P := S2 27689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27689 (by norm_num))
      have g1772033 : 1772033 ∈ P := S2 1772033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1772033 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27689 g27689 1772033 g1772033 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6926) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6926 + 1: 3 | 180077+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 6926 = (2 ^ 200) ^ 34 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g180077 : 180077 ∈ P := S2 180077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 180077 (by norm_num))
      have g30013 : 30013 ∈ P := S1 30013 (by norm_num) (by norm_num) (hnz (by norm_num)) 180077 g180077 (by norm_num)
      have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 30013 g30013 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 180077 g180077 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 6934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6934 + 1: 3^2 | 27737+1.
      rw [show (2:ℕ) ^ 6934 = (2 ^ 200) ^ 34 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g27737 : 27737 ∈ P := S2 27737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27737 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27737 g27737 (by norm_num)
    · have hd := tpd (d := 6938) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6938 + 1: 3^2 | 13877+1.
      rw [show (2:ℕ) ^ 6938 = (2 ^ 200) ^ 34 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13877 : 13877 ∈ P := S2 13877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13877 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13877 g13877 (by norm_num)
    · have hd := tpd (d := 6982) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6982 + 1: 3^2 | 69821+1.
      rw [show (2:ℕ) ^ 6982 = (2 ^ 200) ^ 34 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g69821 : 69821 ∈ P := S2 69821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69821 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 69821 g69821 (by norm_num)
    · have hd := tpd (d := 6998) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^6998 + 1: 3 | 13997+1 and 3 | 38097113+1.
      rw [show (2:ℕ) ^ 6998 = (2 ^ 200) ^ 34 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 34 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13997 : 13997 ∈ P := S2 13997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13997 (by norm_num))
      have g38097113 : 38097113 ∈ P := S2 38097113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38097113 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13997 g13997 38097113 g38097113 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7034) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7034 + 1: 3^2 | 1997657+1.
      rw [show (2:ℕ) ^ 7034 = (2 ^ 200) ^ 35 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1997657 : 1997657 ∈ P := S2 1997657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1997657 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1997657 g1997657 (by norm_num)
    · have hd := tpd (d := 7054) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7054 + 1: 3^2 | 10736189+1.
      rw [show (2:ℕ) ^ 7054 = (2 ^ 200) ^ 35 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10736189 : 10736189 ∈ P := S2 10736189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10736189 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10736189 g10736189 (by norm_num)
    · have hd := tpd (d := 7058) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7058 + 1: 3^2 | 183509+1.
      rw [show (2:ℕ) ^ 7058 = (2 ^ 200) ^ 35 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g183509 : 183509 ∈ P := S2 183509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183509 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 183509 g183509 (by norm_num)
    · have hd := tpd (d := 7078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7078 + 1: 3 | 2491457+1 and 3 | 3425753+1.
      rw [show (2:ℕ) ^ 7078 = (2 ^ 200) ^ 35 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2491457 : 2491457 ∈ P := S2 2491457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2491457 (by norm_num))
      have g3425753 : 3425753 ∈ P := S2 3425753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3425753 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2491457 g2491457 3425753 g3425753 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7082) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7082 + 1: 3^2 | 269117+1.
      rw [show (2:ℕ) ^ 7082 = (2 ^ 200) ^ 35 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g269117 : 269117 ∈ P := S2 269117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 269117 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269117 g269117 (by norm_num)
    · have hd := tpd (d := 7094) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7094 + 1: 3^2 | 18955169+1.
      rw [show (2:ℕ) ^ 7094 = (2 ^ 200) ^ 35 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g18955169 : 18955169 ∈ P := S2 18955169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18955169 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18955169 g18955169 (by norm_num)
    · have hd := tpd (d := 7118) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7118 + 1: 3^2 | 31917113+1.
      rw [show (2:ℕ) ^ 7118 = (2 ^ 200) ^ 35 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31917113 : 31917113 ∈ P := S2 31917113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31917113 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 31917113 g31917113 (by norm_num)
    · have hd := tpd (d := 7162) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7162 + 1: 3 | 28649+1 and 3 | 114593+1.
      rw [show (2:ℕ) ^ 7162 = (2 ^ 200) ^ 35 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28649 : 28649 ∈ P := S2 28649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28649 (by norm_num))
      have g114593 : 114593 ∈ P := S2 114593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114593 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 28649 g28649 114593 g114593 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7166 + 1: 3^2 | 57329+1.
      rw [show (2:ℕ) ^ 7166 = (2 ^ 200) ^ 35 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g57329 : 57329 ∈ P := S2 57329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57329 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 57329 g57329 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 3588 ≤ q) (h2 : q < 3738)
    (hS : q ∉ ([3613, 3617, 3671, 3673, 3677, 3727, 3733] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 3588 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [3613, 3617, 3671, 3673, 3677, 3727, 3733].elem k || [3593, 3607, 3623, 3631, 3637, 3643, 3659, 3691, 3697, 3701, 3709, 3719].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 7186) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7186 + 1: 3^2 | 1063529+1.
      rw [show (2:ℕ) ^ 7186 = (2 ^ 200) ^ 35 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 35 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1063529 : 1063529 ∈ P := S2 1063529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1063529 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1063529 g1063529 (by norm_num)
    · have hd := tpd (d := 7214) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7214 + 1: 79 | 157+1 and 79 | 865681+1.
      rw [show (2:ℕ) ^ 7214 = (2 ^ 200) ^ 36 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g865681 : 865681 ∈ P := S2 865681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 865681 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 865681 g865681 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7246) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7246 + 1: 3^2 | 4289633+1.
      rw [show (2:ℕ) ^ 7246 = (2 ^ 200) ^ 36 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4289633 : 4289633 ∈ P := S2 4289633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4289633 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4289633 g4289633 (by norm_num)
    · have hd := tpd (d := 7262) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7262 + 1: 3 | 16964033+1 and 3 | 59+1.
      rw [show (2:ℕ) ^ 7262 = (2 ^ 200) ^ 36 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g16964033 : 16964033 ∈ P := S2 16964033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16964033 (by norm_num))
      have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 16964033 g16964033 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16964033 g16964033 59 g59 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7274) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7274 + 1: 3 | 14549+1 and 3 | 101837+1.
      rw [show (2:ℕ) ^ 7274 = (2 ^ 200) ^ 36 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g14549 : 14549 ∈ P := S2 14549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14549 (by norm_num))
      have g101837 : 101837 ∈ P := S2 101837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 101837 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14549 g14549 101837 g101837 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7286) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7286 + 1: 3 | 137+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 7286 = (2 ^ 200) ^ 36 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g43717 : 43717 ∈ P := S2 43717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 43717 (by norm_num))
      have g21859 : 21859 ∈ P := S1 21859 (by norm_num) (by norm_num) (hnz (by norm_num)) 43717 g43717 (by norm_num)
      have g1093 : 1093 ∈ P := S1 1093 (by norm_num) (by norm_num) (hnz (by norm_num)) 21859 g21859 (by norm_num)
      have g547 : 547 ∈ P := S1 547 (by norm_num) (by norm_num) (hnz (by norm_num)) 1093 g1093 (by norm_num)
      have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7318) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7318 + 1: 7^2 | 18265729+1.
      rw [show (2:ℕ) ^ 7318 = (2 ^ 200) ^ 36 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g18265729 : 18265729 ∈ P := S2 18265729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18265729 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 18265729 g18265729 (by norm_num)
    · have hd := tpd (d := 7382) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7382 + 1: 3^2 | 53+1.
      rw [show (2:ℕ) ^ 7382 = (2 ^ 200) ^ 36 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g103349 : 103349 ∈ P := S2 103349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 103349 (by norm_num))
      have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 103349 g103349 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
    · have hd := tpd (d := 7394) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7394 + 1: 79 | 157+1 and 79 | 621097+1.
      rw [show (2:ℕ) ^ 7394 = (2 ^ 200) ^ 36 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 36 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g621097 : 621097 ∈ P := S2 621097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 621097 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 621097 g621097 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7402) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7402 + 1: 7 | 13+1 and 7 | 1399+1.
      rw [show (2:ℕ) ^ 7402 = (2 ^ 200) ^ 37 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g39793153 : 39793153 ∈ P := S2 39793153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39793153 (by norm_num))
      have g19896577 : 19896577 ∈ P := S1 19896577 (by norm_num) (by norm_num) (hnz (by norm_num)) 39793153 g39793153 (by norm_num)
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19896577 g19896577 (by norm_num)
      have g1399 : 1399 ∈ P := S1 1399 (by norm_num) (by norm_num) (hnz (by norm_num)) 19896577 g19896577 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 1399 g1399 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7418 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 7418 = (2 ^ 200) ^ 37 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5756369 : 5756369 ∈ P := S2 5756369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5756369 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 5756369 g5756369 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 7438) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7438 + 1: 3^2 | 29753+1.
      rw [show (2:ℕ) ^ 7438 = (2 ^ 200) ^ 37 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g29753 : 29753 ∈ P := S2 29753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29753 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29753 g29753 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 3738 ≤ q) (h2 : q < 3888)
    (hS : q ∉ ([3761, 3797, 3823, 3863] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 3738 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [3761, 3797, 3823, 3863].elem k || [3739, 3767, 3769, 3779, 3793, 3803, 3821, 3833, 3847, 3851, 3853, 3877, 3881].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 7478) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7478 + 1: 3^2 | 14957+1.
      rw [show (2:ℕ) ^ 7478 = (2 ^ 200) ^ 37 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g14957 : 14957 ∈ P := S2 14957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14957 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14957 g14957 (by norm_num)
    · have hd := tpd (d := 7534) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7534 + 1: 7 | 13+1 and 7 | 41+1.
      rw [show (2:ℕ) ^ 7534 = (2 ^ 200) ^ 37 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g135613 : 135613 ∈ P := S2 135613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135613 (by norm_num))
      have g67807 : 67807 ∈ P := S1 67807 (by norm_num) (by norm_num) (hnz (by norm_num)) 135613 g135613 (by norm_num)
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 67807 g67807 (by norm_num)
      have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 67807 g67807 (by norm_num)
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7538) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7538 + 1: 3^2 | 12181409+1.
      rw [show (2:ℕ) ^ 7538 = (2 ^ 200) ^ 37 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12181409 : 12181409 ∈ P := S2 12181409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12181409 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12181409 g12181409 (by norm_num)
    · have hd := tpd (d := 7558) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7558 + 1: 3^2 | 449+1.
      rw [show (2:ℕ) ^ 7558 = (2 ^ 200) ^ 37 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g90697 : 90697 ∈ P := S2 90697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90697 (by norm_num))
      have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 90697 g90697 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
    · have hd := tpd (d := 7586) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7586 + 1: 3^2 | 15173+1.
      rw [show (2:ℕ) ^ 7586 = (2 ^ 200) ^ 37 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 37 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g15173 : 15173 ∈ P := S2 15173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15173 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 15173 g15173 (by norm_num)
    · have hd := tpd (d := 7606) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7606 + 1: 3 | 11+1 and 3 | 83+1.
      rw [show (2:ℕ) ^ 7606 = (2 ^ 200) ^ 38 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g365089 : 365089 ∈ P := S2 365089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 365089 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 365089 g365089 (by norm_num)
      have g3319 : 3319 ∈ P := S1 3319 (by norm_num) (by norm_num) (hnz (by norm_num)) 365089 g365089 (by norm_num)
      have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 3319 g3319 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 83 g83 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7642) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7642 + 1: 3^2 | 1360277+1.
      rw [show (2:ℕ) ^ 7642 = (2 ^ 200) ^ 38 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1360277 : 1360277 ∈ P := S2 1360277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1360277 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1360277 g1360277 (by norm_num)
    · have hd := tpd (d := 7666) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7666 + 1: 3^2 | 20360897+1.
      rw [show (2:ℕ) ^ 7666 = (2 ^ 200) ^ 38 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20360897 : 20360897 ∈ P := S2 20360897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20360897 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20360897 g20360897 (by norm_num)
    · have hd := tpd (d := 7694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7694 + 1: 3 | 61553+1 and 3 | 24482309+1.
      rw [show (2:ℕ) ^ 7694 = (2 ^ 200) ^ 38 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g61553 : 61553 ∈ P := S2 61553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 61553 (by norm_num))
      have g24482309 : 24482309 ∈ P := S2 24482309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24482309 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 61553 g61553 24482309 g24482309 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7702) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7702 + 1: 79 | 157+1 and 79 | 30809+1.
      rw [show (2:ℕ) ^ 7702 = (2 ^ 200) ^ 38 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g30809 : 30809 ∈ P := S2 30809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30809 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 30809 g30809 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7706) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7706 + 1: 3^2 | 616481+1.
      rw [show (2:ℕ) ^ 7706 = (2 ^ 200) ^ 38 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g616481 : 616481 ∈ P := S2 616481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 616481 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 616481 g616481 (by norm_num)
    · have hd := tpd (d := 7754) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7754 + 1: 3^2 | 2899997+1.
      rw [show (2:ℕ) ^ 7754 = (2 ^ 200) ^ 38 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2899997 : 2899997 ∈ P := S2 2899997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2899997 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2899997 g2899997 (by norm_num)
    · have hd := tpd (d := 7762) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7762 + 1: 3 | 124193+1 and 3 | 1893929+1.
      rw [show (2:ℕ) ^ 7762 = (2 ^ 200) ^ 38 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g124193 : 124193 ∈ P := S2 124193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 124193 (by norm_num))
      have g1893929 : 1893929 ∈ P := S2 1893929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1893929 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 124193 g124193 1893929 g1893929 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c11 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 3888 ≤ q) (h2 : q < 4038)
    (hS : q ∉ ([3917, 3919, 3929, 3947, 3989, 4019, 4021] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 3888 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [3917, 3919, 3929, 3947, 3989, 4019, 4021].elem k || [3889, 3907, 3911, 3923, 3931, 3943, 3967, 4001, 4003, 4007, 4013, 4027].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 7778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7778 + 1: 3 | 108893+1 and 3 | 575573+1.
      rw [show (2:ℕ) ^ 7778 = (2 ^ 200) ^ 38 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 38 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g108893 : 108893 ∈ P := S2 108893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 108893 (by norm_num))
      have g575573 : 575573 ∈ P := S2 575573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 575573 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 108893 g108893 575573 g575573 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 7814) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7814 + 1: 3^2 | 521+1.
      rw [show (2:ℕ) ^ 7814 = (2 ^ 200) ^ 39 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g15629 : 15629 ∈ P := S2 15629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15629 (by norm_num))
      have g521 : 521 ∈ P := S1 521 (by norm_num) (by norm_num) (hnz (by norm_num)) 15629 g15629 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 521 g521 (by norm_num)
    · have hd := tpd (d := 7822) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7822 + 1: 3^2 | 7868933+1.
      rw [show (2:ℕ) ^ 7822 = (2 ^ 200) ^ 39 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7868933 : 7868933 ∈ P := S2 7868933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7868933 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7868933 g7868933 (by norm_num)
    · have hd := tpd (d := 7846) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7846 + 1: 3^2 | 4315301+1.
      rw [show (2:ℕ) ^ 7846 = (2 ^ 200) ^ 39 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4315301 : 4315301 ∈ P := S2 4315301 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4315301 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4315301 g4315301 (by norm_num)
    · have hd := tpd (d := 7862) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7862 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 7862 = (2 ^ 200) ^ 39 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g298757 : 298757 ∈ P := S2 298757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 298757 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 298757 g298757 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 7886) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7886 + 1: 23^2 | 851689+1.
      rw [show (2:ℕ) ^ 7886 = (2 ^ 200) ^ 39 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g851689 : 851689 ∈ P := S2 851689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 851689 (by norm_num))
      exact S6 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 851689 g851689 (by norm_num)
    · have hd := tpd (d := 7934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^7934 + 1: 3^2 | 197+1.
      rw [show (2:ℕ) ^ 7934 = (2 ^ 200) ^ 39 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 39 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13487801 : 13487801 ∈ P := S2 13487801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13487801 (by norm_num))
      have g197 : 197 ∈ P := S1 197 (by norm_num) (by norm_num) (hnz (by norm_num)) 13487801 g13487801 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 197 g197 (by norm_num)
    · have hd := tpd (d := 8002) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8002 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 8002 = (2 ^ 200) ^ 40 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4113029 : 4113029 ∈ P := S2 4113029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4113029 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 4113029 g4113029 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 8006) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8006 + 1: 7 | 624469+1 and 7 | 811+1.
      rw [show (2:ℕ) ^ 8006 = (2 ^ 200) ^ 40 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g624469 : 624469 ∈ P := S2 624469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 624469 (by norm_num))
      have g811 : 811 ∈ P := S1 811 (by norm_num) (by norm_num) (hnz (by norm_num)) 624469 g624469 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 624469 g624469 811 g811 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8014) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8014 + 1: 3^2 | 32057+1.
      rw [show (2:ℕ) ^ 8014 = (2 ^ 200) ^ 40 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32057 : 32057 ∈ P := S2 32057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32057 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32057 g32057 (by norm_num)
    · have hd := tpd (d := 8026) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8026 + 1: 11^2 | 48157+1.
      rw [show (2:ℕ) ^ 8026 = (2 ^ 200) ^ 40 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g48157 : 48157 ∈ P := S2 48157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48157 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 48157 g48157 (by norm_num)
    · have hd := tpd (d := 8054) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8054 + 1: 3 | 64433+1 and 3 | 11130629+1.
      rw [show (2:ℕ) ^ 8054 = (2 ^ 200) ^ 40 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g64433 : 64433 ∈ P := S2 64433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64433 (by norm_num))
      have g11130629 : 11130629 ∈ P := S2 11130629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11130629 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 64433 g64433 11130629 g11130629 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c12 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 4038 ≤ q) (h2 : q < 4188)
    (hS : q ∉ ([4093, 4099, 4129, 4153, 4177] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 4038 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [4093, 4099, 4129, 4153, 4177].elem k || [4049, 4051, 4057, 4073, 4079, 4091, 4111, 4127, 4133, 4139, 4157, 4159].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 8098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8098 + 1: 3 | 113+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 8098 = (2 ^ 200) ^ 40 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g48589 : 48589 ∈ P := S2 48589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 48589 (by norm_num))
      have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 48589 g48589 (by norm_num)
      have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 48589 g48589 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8102) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8102 + 1: 3 | 11634473+1 and 3 | 47+1.
      rw [show (2:ℕ) ^ 8102 = (2 ^ 200) ^ 40 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11634473 : 11634473 ∈ P := S2 11634473 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11634473 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 11634473 g11634473 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11634473 g11634473 47 g47 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8114) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8114 + 1: 3^2 | 4787261+1.
      rw [show (2:ℕ) ^ 8114 = (2 ^ 200) ^ 40 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4787261 : 4787261 ∈ P := S2 4787261 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4787261 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4787261 g4787261 (by norm_num)
    · have hd := tpd (d := 8146) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8146 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 8146 = (2 ^ 200) ^ 40 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g244381 : 244381 ∈ P := S2 244381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 244381 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 244381 g244381 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 8158) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8158 + 1: 3^2 | 32633+1.
      rw [show (2:ℕ) ^ 8158 = (2 ^ 200) ^ 40 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32633 : 32633 ∈ P := S2 32633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32633 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32633 g32633 (by norm_num)
    · have hd := tpd (d := 8182) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8182 + 1: 79 | 157+1 and 79 | 1579+1.
      rw [show (2:ℕ) ^ 8182 = (2 ^ 200) ^ 40 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 40 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g32842549 : 32842549 ∈ P := S2 32842549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32842549 (by norm_num))
      have g50527 : 50527 ∈ P := S1 50527 (by norm_num) (by norm_num) (hnz (by norm_num)) 32842549 g32842549 (by norm_num)
      have g1579 : 1579 ∈ P := S1 1579 (by norm_num) (by norm_num) (hnz (by norm_num)) 50527 g50527 (by norm_num)
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 1579 g1579 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8222) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8222 + 1: 3^2 | 411101+1.
      rw [show (2:ℕ) ^ 8222 = (2 ^ 200) ^ 41 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g411101 : 411101 ∈ P := S2 411101 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 411101 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 411101 g411101 (by norm_num)
    · have hd := tpd (d := 8254) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8254 + 1: 3^2 | 34667+1.
      rw [show (2:ℕ) ^ 8254 = (2 ^ 200) ^ 41 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g346669 : 346669 ∈ P := S2 346669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 346669 (by norm_num))
      have g34667 : 34667 ∈ P := S1 34667 (by norm_num) (by norm_num) (hnz (by norm_num)) 346669 g346669 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34667 g34667 (by norm_num)
    · have hd := tpd (d := 8266) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8266 + 1: 3^2 | 479429+1.
      rw [show (2:ℕ) ^ 8266 = (2 ^ 200) ^ 41 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g479429 : 479429 ∈ P := S2 479429 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 479429 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 479429 g479429 (by norm_num)
    · have hd := tpd (d := 8278) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8278 + 1: 3 | 33113+1 and 3 | 927137+1.
      rw [show (2:ℕ) ^ 8278 = (2 ^ 200) ^ 41 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g33113 : 33113 ∈ P := S2 33113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33113 (by norm_num))
      have g927137 : 927137 ∈ P := S2 927137 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 927137 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33113 g33113 927137 g927137 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8314) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8314 + 1: 3 | 311+1 and 3 | 401+1.
      rw [show (2:ℕ) ^ 8314 = (2 ^ 200) ^ 41 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g249421 : 249421 ∈ P := S2 249421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 249421 (by norm_num))
      have g311 : 311 ∈ P := S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 249421 g249421 (by norm_num)
      have g401 : 401 ∈ P := S1 401 (by norm_num) (by norm_num) (hnz (by norm_num)) 249421 g249421 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 401 g401 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8318) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8318 + 1: 3 | 1164521+1 and 3 | 194087+1.
      rw [show (2:ℕ) ^ 8318 = (2 ^ 200) ^ 41 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 41 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1164521 : 1164521 ∈ P := S2 1164521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1164521 (by norm_num))
      have g194087 : 194087 ∈ P := S1 194087 (by norm_num) (by norm_num) (hnz (by norm_num)) 1164521 g1164521 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1164521 g1164521 194087 g194087 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c13 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 4188 ≤ q) (h2 : q < 4338)
    (hS : q ∉ ([4211, 4229, 4241, 4243] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 4188 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [4211, 4229, 4241, 4243].elem k || [4201, 4217, 4219, 4231, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 8402) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8402 + 1: 3 | 4100177+1 and 3 | 257+1.
      rw [show (2:ℕ) ^ 8402 = (2 ^ 200) ^ 42 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4100177 : 4100177 ∈ P := S2 4100177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4100177 (by norm_num))
      have g257 : 257 ∈ P := S1 257 (by norm_num) (by norm_num) (hnz (by norm_num)) 4100177 g4100177 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4100177 g4100177 257 g257 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8434) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8434 + 1: 3^2 | 2563937+1.
      rw [show (2:ℕ) ^ 8434 = (2 ^ 200) ^ 42 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2563937 : 2563937 ∈ P := S2 2563937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2563937 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2563937 g2563937 (by norm_num)
    · have hd := tpd (d := 8438) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8438 + 1: 3 | 168761+1 and 3 | 27710393+1.
      rw [show (2:ℕ) ^ 8438 = (2 ^ 200) ^ 42 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g168761 : 168761 ∈ P := S2 168761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 168761 (by norm_num))
      have g27710393 : 27710393 ∈ P := S2 27710393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27710393 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 168761 g168761 27710393 g27710393 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8462) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8462 + 1: 3^2 | 53+1.
      rw [show (2:ℕ) ^ 8462 = (2 ^ 200) ^ 42 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g50773 : 50773 ∈ P := S2 50773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50773 (by norm_num))
      have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 50773 g50773 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)
    · have hd := tpd (d := 8506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8506 + 1: 3^2 | 2738933+1.
      rw [show (2:ℕ) ^ 8506 = (2 ^ 200) ^ 42 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2738933 : 2738933 ∈ P := S2 2738933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2738933 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2738933 g2738933 (by norm_num)
    · have hd := tpd (d := 8518) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8518 + 1: 3^2 | 269+1.
      rw [show (2:ℕ) ^ 8518 = (2 ^ 200) ^ 42 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g51109 : 51109 ∈ P := S2 51109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51109 (by norm_num))
      have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 51109 g51109 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 (by norm_num)
    · have hd := tpd (d := 8522) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8522 + 1: 3^2 | 170441+1.
      rw [show (2:ℕ) ^ 8522 = (2 ^ 200) ^ 42 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g170441 : 170441 ∈ P := S2 170441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 170441 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 170441 g170441 (by norm_num)
    · have hd := tpd (d := 8542) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8542 + 1: 3 | 4339337+1 and 3 | 137+1.
      rw [show (2:ℕ) ^ 8542 = (2 ^ 200) ^ 42 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4339337 : 4339337 ∈ P := S2 4339337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4339337 (by norm_num))
      have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 4339337 g4339337 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4339337 g4339337 137 g137 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8546) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8546 + 1: 3 | 17093+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 8546 = (2 ^ 200) ^ 42 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17093 : 17093 ∈ P := S2 17093 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17093 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 17093 g17093 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17093 g17093 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8566 + 1: 3 | 5276657+1 and 3 | 1031+1.
      rw [show (2:ℕ) ^ 8566 = (2 ^ 200) ^ 42 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5276657 : 5276657 ∈ P := S2 5276657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5276657 (by norm_num))
      have g1031 : 1031 ∈ P := S1 1031 (by norm_num) (by norm_num) (hnz (by norm_num)) 5276657 g5276657 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5276657 g5276657 1031 g1031 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8578 + 1: 3^2 | 3997349+1.
      rw [show (2:ℕ) ^ 8578 = (2 ^ 200) ^ 42 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3997349 : 3997349 ∈ P := S2 3997349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3997349 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3997349 g3997349 (by norm_num)
    · have hd := tpd (d := 8594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8594 + 1: 3^2 | 17189+1.
      rw [show (2:ℕ) ^ 8594 = (2 ^ 200) ^ 42 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 42 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17189 : 17189 ∈ P := S2 17189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17189 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17189 g17189 (by norm_num)
    · have hd := tpd (d := 8654) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8654 + 1: 3 | 69233+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 8654 = (2 ^ 200) ^ 43 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g69233 : 69233 ∈ P := S2 69233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69233 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 69233 g69233 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 69233 g69233 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8674) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8674 + 1: 3^2 | 242873+1.
      rw [show (2:ℕ) ^ 8674 = (2 ^ 200) ^ 43 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g242873 : 242873 ∈ P := S2 242873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 242873 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 242873 g242873 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c14 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 4338 ≤ q) (h2 : q < 4488)
    (hS : q ∉ ([4339, 4357, 4373, 4421, 4451, 4463] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 4338 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [4339, 4357, 4373, 4421, 4451, 4463].elem k || [4349, 4363, 4391, 4397, 4409, 4423, 4441, 4447, 4457, 4481, 4483].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 8698) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8698 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 8698 = (2 ^ 200) ^ 43 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g52189 : 52189 ∈ P := S2 52189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52189 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 52189 g52189 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 8726) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8726 + 1: 3 | 210359+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 8726 = (2 ^ 200) ^ 43 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g11780101 : 11780101 ∈ P := S2 11780101 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11780101 (by norm_num))
      have g5890051 : 5890051 ∈ P := S1 5890051 (by norm_num) (by norm_num) (hnz (by norm_num)) 11780101 g11780101 (by norm_num)
      have g210359 : 210359 ∈ P := S1 210359 (by norm_num) (by norm_num) (hnz (by norm_num)) 5890051 g5890051 (by norm_num)
      have g1753 : 1753 ∈ P := S1 1753 (by norm_num) (by norm_num) (hnz (by norm_num)) 210359 g210359 (by norm_num)
      have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 1753 g1753 (by norm_num)
      have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 210359 g210359 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8782) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8782 + 1: 3 | 35129+1 and 3 | 25643441+1.
      rw [show (2:ℕ) ^ 8782 = (2 ^ 200) ^ 43 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g35129 : 35129 ∈ P := S2 35129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35129 (by norm_num))
      have g25643441 : 25643441 ∈ P := S2 25643441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25643441 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 35129 g35129 25643441 g25643441 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8794) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8794 + 1: 7 | 13+1 and 7 | 139+1.
      rw [show (2:ℕ) ^ 8794 = (2 ^ 200) ^ 43 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 43 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g263821 : 263821 ∈ P := S2 263821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 263821 (by norm_num))
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 263821 g263821 (by norm_num)
      have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 263821 g263821 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 139 g139 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8818) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8818 + 1: 3^2 | 2151593+1.
      rw [show (2:ℕ) ^ 8818 = (2 ^ 200) ^ 44 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2151593 : 2151593 ∈ P := S2 2151593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2151593 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2151593 g2151593 (by norm_num)
    · have hd := tpd (d := 8846) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8846 + 1: 13^2 | 337+1.
      rw [show (2:ℕ) ^ 8846 = (2 ^ 200) ^ 44 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g70769 : 70769 ∈ P := S2 70769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70769 (by norm_num))
      have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 70769 g70769 (by norm_num)
      exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
    · have hd := tpd (d := 8882) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8882 + 1: 3 | 23+1 and 3 | 41+1.
      rw [show (2:ℕ) ^ 8882 = (2 ^ 200) ^ 44 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6021997 : 6021997 ∈ P := S2 6021997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6021997 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6021997 g6021997 (by norm_num)
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 6021997 g6021997 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 8894) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8894 + 1: 3^2 | 593+1.
      rw [show (2:ℕ) ^ 8894 = (2 ^ 200) ^ 44 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17789 : 17789 ∈ P := S2 17789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17789 (by norm_num))
      have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 17789 g17789 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 593 g593 (by norm_num)
    · have hd := tpd (d := 8914) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8914 + 1: 313 | 1+5^4 and 313 | 27045077+1.
      rw [show (2:ℕ) ^ 8914 = (2 ^ 200) ^ 44 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g27045077 : 27045077 ∈ P := S2 27045077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27045077 (by norm_num))
      exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 27045077 g27045077 (by norm_num)
    · have hd := tpd (d := 8962) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8962 + 1: 11^2 | 268861+1.
      rw [show (2:ℕ) ^ 8962 = (2 ^ 200) ^ 44 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g268861 : 268861 ∈ P := S2 268861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 268861 (by norm_num))
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 268861 g268861 (by norm_num)
    · have hd := tpd (d := 8966) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8966 + 1: 3^2 | 233117+1.
      rw [show (2:ℕ) ^ 8966 = (2 ^ 200) ^ 44 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g233117 : 233117 ∈ P := S2 233117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 233117 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 233117 g233117 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c15 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 4488 ≤ q) (h2 : q < 4638)
    (hS : q ∉ ([4517, 4547, 4561, 4597] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 4488 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [4517, 4547, 4561, 4597].elem k || [4493, 4507, 4513, 4519, 4523, 4549, 4567, 4583, 4591, 4603, 4621, 4637].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 8986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^8986 + 1: 79 | 157+1 and 79 | 43133+1.
      rw [show (2:ℕ) ^ 8986 = (2 ^ 200) ^ 44 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 44 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g431329 : 431329 ∈ P := S2 431329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 431329 (by norm_num))
      have g43133 : 43133 ∈ P := S1 43133 (by norm_num) (by norm_num) (hnz (by norm_num)) 431329 g431329 (by norm_num)
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 43133 g43133 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9014) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9014 + 1: 3 | 5534597+1 and 3 | 101+1.
      rw [show (2:ℕ) ^ 9014 = (2 ^ 200) ^ 45 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5534597 : 5534597 ∈ P := S2 5534597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5534597 (by norm_num))
      have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5534597 g5534597 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5534597 g5534597 101 g101 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9026) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9026 + 1: 7^2 | 28215277+1.
      rw [show (2:ℕ) ^ 9026 = (2 ^ 200) ^ 45 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28215277 : 28215277 ∈ P := S2 28215277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28215277 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28215277 g28215277 (by norm_num)
    · have hd := tpd (d := 9038) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9038 + 1: 3 | 18077+1 and 3 | 668813+1.
      rw [show (2:ℕ) ^ 9038 = (2 ^ 200) ^ 45 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g18077 : 18077 ∈ P := S2 18077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18077 (by norm_num))
      have g668813 : 668813 ∈ P := S2 668813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 668813 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18077 g18077 668813 g668813 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9046) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9046 + 1: 7 | 54277+1 and 7 | 3877+1.
      rw [show (2:ℕ) ^ 9046 = (2 ^ 200) ^ 45 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g54277 : 54277 ∈ P := S2 54277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54277 (by norm_num))
      have g3877 : 3877 ∈ P := S1 3877 (by norm_num) (by norm_num) (hnz (by norm_num)) 54277 g54277 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 54277 g54277 3877 g3877 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9098 + 1: 3^2 | 809+1.
      rw [show (2:ℕ) ^ 9098 = (2 ^ 200) ^ 45 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17795689 : 17795689 ∈ P := S2 17795689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17795689 (by norm_num))
      have g161779 : 161779 ∈ P := S1 161779 (by norm_num) (by norm_num) (hnz (by norm_num)) 17795689 g17795689 (by norm_num)
      have g8089 : 8089 ∈ P := S1 8089 (by norm_num) (by norm_num) (hnz (by norm_num)) 161779 g161779 (by norm_num)
      have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 8089 g8089 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 809 g809 (by norm_num)
    · have hd := tpd (d := 9134) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9134 + 1: 3^2 | 18269+1.
      rw [show (2:ℕ) ^ 9134 = (2 ^ 200) ^ 45 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g18269 : 18269 ∈ P := S2 18269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18269 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18269 g18269 (by norm_num)
    · have hd := tpd (d := 9166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9166 + 1: 3^2 | 8369+1.
      rw [show (2:ℕ) ^ 9166 = (2 ^ 200) ^ 45 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g384973 : 384973 ∈ P := S2 384973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 384973 (by norm_num))
      have g8369 : 8369 ∈ P := S1 8369 (by norm_num) (by norm_num) (hnz (by norm_num)) 384973 g384973 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8369 g8369 (by norm_num)
    · have hd := tpd (d := 9182) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9182 + 1: 3^2 | 5031737+1.
      rw [show (2:ℕ) ^ 9182 = (2 ^ 200) ^ 45 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 45 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5031737 : 5031737 ∈ P := S2 5031737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5031737 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5031737 g5031737 (by norm_num)
    · have hd := tpd (d := 9206) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9206 + 1: 3^2 | 18413+1.
      rw [show (2:ℕ) ^ 9206 = (2 ^ 200) ^ 46 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g18413 : 18413 ∈ P := S2 18413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18413 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18413 g18413 (by norm_num)
    · have hd := tpd (d := 9242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9242 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 9242 = (2 ^ 200) ^ 46 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g166357 : 166357 ∈ P := S2 166357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 166357 (by norm_num))
      have g373 : 373 ∈ P := S1 373 (by norm_num) (by norm_num) (hnz (by norm_num)) 166357 g166357 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 373 g373 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 9274) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9274 + 1: 3^2 | 37097+1.
      rw [show (2:ℕ) ^ 9274 = (2 ^ 200) ^ 46 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g37097 : 37097 ∈ P := S2 37097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37097 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37097 g37097 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c16 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 4638 ≤ q) (h2 : q < 4788)
    (hS : q ∉ ([4651, 4657, 4663, 4733] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 4638 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [4651, 4657, 4663, 4733].elem k || [4639, 4643, 4649, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4751, 4759, 4783, 4787].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 9278) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9278 + 1: 3^2 | 269+1.
      rw [show (2:ℕ) ^ 9278 = (2 ^ 200) ^ 46 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4008097 : 4008097 ∈ P := S2 4008097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4008097 (by norm_num))
      have g2004049 : 2004049 ∈ P := S1 2004049 (by norm_num) (by norm_num) (hnz (by norm_num)) 4008097 g4008097 (by norm_num)
      have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 2004049 g2004049 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 (by norm_num)
    · have hd := tpd (d := 9286) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9286 + 1: 3^2 | 72431+1.
      rw [show (2:ℕ) ^ 9286 = (2 ^ 200) ^ 46 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g724309 : 724309 ∈ P := S2 724309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 724309 (by norm_num))
      have g72431 : 72431 ∈ P := S1 72431 (by norm_num) (by norm_num) (hnz (by norm_num)) 724309 g724309 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 72431 g72431 (by norm_num)
    · have hd := tpd (d := 9298) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9298 + 1: 7 | 181+1 and 7 | 13+1.
      rw [show (2:ℕ) ^ 9298 = (2 ^ 200) ^ 46 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6638773 : 6638773 ∈ P := S2 6638773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6638773 (by norm_num))
      have g107077 : 107077 ∈ P := S1 107077 (by norm_num) (by norm_num) (hnz (by norm_num)) 6638773 g6638773 (by norm_num)
      have g1447 : 1447 ∈ P := S1 1447 (by norm_num) (by norm_num) (hnz (by norm_num)) 107077 g107077 (by norm_num)
      have g181 : 181 ∈ P := S1 181 (by norm_num) (by norm_num) (hnz (by norm_num)) 1447 g1447 (by norm_num)
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 181 g181 13 g13 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9346) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9346 + 1: 3 | 11+1 and 3 | 419+1.
      rw [show (2:ℕ) ^ 9346 = (2 ^ 200) ^ 46 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g672913 : 672913 ∈ P := S2 672913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 672913 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 672913 g672913 (by norm_num)
      have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 672913 g672913 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 419 g419 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9358) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9358 + 1: 3^2 | 93581+1.
      rw [show (2:ℕ) ^ 9358 = (2 ^ 200) ^ 46 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g93581 : 93581 ∈ P := S2 93581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 93581 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 93581 g93581 (by norm_num)
    · have hd := tpd (d := 9382) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9382 + 1: 3^2 | 37529+1.
      rw [show (2:ℕ) ^ 9382 = (2 ^ 200) ^ 46 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 46 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g37529 : 37529 ∈ P := S2 37529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37529 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37529 g37529 (by norm_num)
    · have hd := tpd (d := 9406) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9406 + 1: 3^2 | 150497+1.
      rw [show (2:ℕ) ^ 9406 = (2 ^ 200) ^ 47 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g150497 : 150497 ∈ P := S2 150497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150497 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 150497 g150497 (by norm_num)
    · have hd := tpd (d := 9442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9442 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 9442 = (2 ^ 200) ^ 47 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g226609 : 226609 ∈ P := S2 226609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 226609 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 226609 g226609 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 9446) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9446 + 1: 3 | 5459789+1 and 3 | 21159041+1.
      rw [show (2:ℕ) ^ 9446 = (2 ^ 200) ^ 47 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5459789 : 5459789 ∈ P := S2 5459789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5459789 (by norm_num))
      have g21159041 : 21159041 ∈ P := S2 21159041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21159041 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5459789 g5459789 21159041 g21159041 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9458 + 1: 3^2 | 18917+1.
      rw [show (2:ℕ) ^ 9458 = (2 ^ 200) ^ 47 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g18917 : 18917 ∈ P := S2 18917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18917 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18917 g18917 (by norm_num)
    · have hd := tpd (d := 9502) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9502 + 1: 3^2 | 14804117+1.
      rw [show (2:ℕ) ^ 9502 = (2 ^ 200) ^ 47 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g14804117 : 14804117 ∈ P := S2 14804117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14804117 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14804117 g14804117 (by norm_num)
    · have hd := tpd (d := 9518) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9518 + 1: 3 | 19037+1 and 3 | 167+1.
      rw [show (2:ℕ) ^ 9518 = (2 ^ 200) ^ 47 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19037 : 19037 ∈ P := S2 19037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19037 (by norm_num))
      have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 19037 g19037 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19037 g19037 167 g167 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9566 + 1: 3 | 12531461+1 and 3 | 29+1.
      rw [show (2:ℕ) ^ 9566 = (2 ^ 200) ^ 47 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12531461 : 12531461 ∈ P := S2 12531461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12531461 (by norm_num))
      have g2088577 : 2088577 ∈ P := S1 2088577 (by norm_num) (by norm_num) (hnz (by norm_num)) 12531461 g12531461 (by norm_num)
      have g1044289 : 1044289 ∈ P := S1 1044289 (by norm_num) (by norm_num) (hnz (by norm_num)) 2088577 g2088577 (by norm_num)
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1044289 g1044289 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12531461 g12531461 29 g29 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9574) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9574 + 1: 3 | 325517+1 and 3 | 227+1.
      rw [show (2:ℕ) ^ 9574 = (2 ^ 200) ^ 47 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g325517 : 325517 ∈ P := S2 325517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 325517 (by norm_num))
      have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 325517 g325517 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 325517 g325517 227 g227 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c17 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 4788 ≤ q) (h2 : q < 4938)
    (hS : q ∉ ([4789, 4793, 4813, 4861, 4871, 4903, 4909] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 4788 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [4789, 4793, 4813, 4861, 4871, 4903, 4909].elem k || [4799, 4801, 4817, 4831, 4877, 4889, 4919, 4931, 4933, 4937].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 9598) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9598 + 1: 3^2 | 38393+1.
      rw [show (2:ℕ) ^ 9598 = (2 ^ 200) ^ 47 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 47 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g38393 : 38393 ∈ P := S2 38393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38393 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 38393 g38393 (by norm_num)
    · have hd := tpd (d := 9602) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9602 + 1: 3^2 | 5377121+1.
      rw [show (2:ℕ) ^ 9602 = (2 ^ 200) ^ 48 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5377121 : 5377121 ∈ P := S2 5377121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5377121 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5377121 g5377121 (by norm_num)
    · have hd := tpd (d := 9634) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9634 + 1: 3 | 1483637+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 9634 = (2 ^ 200) ^ 48 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1483637 : 1483637 ∈ P := S2 1483637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1483637 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1483637 g1483637 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1483637 g1483637 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9662) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9662 + 1: 3^2 | 1526597+1.
      rw [show (2:ℕ) ^ 9662 = (2 ^ 200) ^ 48 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1526597 : 1526597 ∈ P := S2 1526597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1526597 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1526597 g1526597 (by norm_num)
    · have hd := tpd (d := 9754) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9754 + 1: 3^2 | 827+1.
      rw [show (2:ℕ) ^ 9754 = (2 ^ 200) ^ 48 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3511441 : 3511441 ∈ P := S2 3511441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3511441 (by norm_num))
      have g827 : 827 ∈ P := S1 827 (by norm_num) (by norm_num) (hnz (by norm_num)) 3511441 g3511441 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 827 g827 (by norm_num)
    · have hd := tpd (d := 9778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9778 + 1: 3^2 | 1799153+1.
      rw [show (2:ℕ) ^ 9778 = (2 ^ 200) ^ 48 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 48 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1799153 : 1799153 ∈ P := S2 1799153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1799153 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1799153 g1799153 (by norm_num)
    · have hd := tpd (d := 9838) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9838 + 1: 3 | 31737389+1 and 3 | 10271+1.
      rw [show (2:ℕ) ^ 9838 = (2 ^ 200) ^ 49 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31737389 : 31737389 ∈ P := S2 31737389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31737389 (by norm_num))
      have g10271 : 10271 ∈ P := S1 10271 (by norm_num) (by norm_num) (hnz (by norm_num)) 31737389 g31737389 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 31737389 g31737389 10271 g10271 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9862) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9862 + 1: 3^2 | 98621+1.
      rw [show (2:ℕ) ^ 9862 = (2 ^ 200) ^ 49 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g98621 : 98621 ∈ P := S2 98621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 98621 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 98621 g98621 (by norm_num)
    · have hd := tpd (d := 9866) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9866 + 1: 3^2 | 78929+1.
      rw [show (2:ℕ) ^ 9866 = (2 ^ 200) ^ 49 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g78929 : 78929 ∈ P := S2 78929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 78929 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 78929 g78929 (by norm_num)
    · have hd := tpd (d := 9874) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9874 + 1: 3^2 | 3357161+1.
      rw [show (2:ℕ) ^ 9874 = (2 ^ 200) ^ 49 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3357161 : 3357161 ∈ P := S2 3357161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3357161 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3357161 g3357161 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c18 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 4938 ≤ q) (h2 : q < 5088)
    (hS : q ∉ ([4957, 4967, 5021, 5023, 5077, 5081] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 4938 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [4957, 4967, 5021, 5023, 5077, 5081].elem k || [4943, 4951, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5039, 5051, 5059, 5087].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 9886) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9886 + 1: 3^2 | 1641077+1.
      rw [show (2:ℕ) ^ 9886 = (2 ^ 200) ^ 49 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1641077 : 1641077 ∈ P := S2 1641077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1641077 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1641077 g1641077 (by norm_num)
    · have hd := tpd (d := 9902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9902 + 1: 3^2 | 2574521+1.
      rw [show (2:ℕ) ^ 9902 = (2 ^ 200) ^ 49 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2574521 : 2574521 ∈ P := S2 2574521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2574521 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2574521 g2574521 (by norm_num)
    · have hd := tpd (d := 9938) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9938 + 1: 3 | 496901+1 and 3 | 1749089+1.
      rw [show (2:ℕ) ^ 9938 = (2 ^ 200) ^ 49 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g496901 : 496901 ∈ P := S2 496901 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 496901 (by norm_num))
      have g1749089 : 1749089 ∈ P := S2 1749089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1749089 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 496901 g496901 1749089 g1749089 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9946) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9946 + 1: 13^2 | 19603+1.
      rw [show (2:ℕ) ^ 9946 = (2 ^ 200) ^ 49 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13486777 : 13486777 ∈ P := S2 13486777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13486777 (by norm_num))
      have g156823 : 156823 ∈ P := S1 156823 (by norm_num) (by norm_num) (hnz (by norm_num)) 13486777 g13486777 (by norm_num)
      have g19603 : 19603 ∈ P := S1 19603 (by norm_num) (by norm_num) (hnz (by norm_num)) 156823 g156823 (by norm_num)
      exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 19603 g19603 (by norm_num)
    · have hd := tpd (d := 9974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9974 + 1: 3 | 19949+1 and 3 | 1037297+1.
      rw [show (2:ℕ) ^ 9974 = (2 ^ 200) ^ 49 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19949 : 19949 ∈ P := S2 19949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19949 (by norm_num))
      have g1037297 : 1037297 ∈ P := S2 1037297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1037297 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19949 g19949 1037297 g1037297 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 9986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9986 + 1: 3^2 | 3329+1.
      rw [show (2:ℕ) ^ 9986 = (2 ^ 200) ^ 49 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19973 : 19973 ∈ P := S2 19973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19973 (by norm_num))
      have g3329 : 3329 ∈ P := S1 3329 (by norm_num) (by norm_num) (hnz (by norm_num)) 19973 g19973 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3329 g3329 (by norm_num)
    · have hd := tpd (d := 9998) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^9998 + 1: 3^2 | 19997+1.
      rw [show (2:ℕ) ^ 9998 = (2 ^ 200) ^ 49 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 49 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19997 : 19997 ∈ P := S2 19997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19997 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19997 g19997 (by norm_num)
    · have hd := tpd (d := 10006) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10006 + 1: 3^2 | 2447+1.
      rw [show (2:ℕ) ^ 10006 = (2 ^ 200) ^ 50 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19991989 : 19991989 ∈ P := S2 19991989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19991989 (by norm_num))
      have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 19991989 g19991989 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2447 g2447 (by norm_num)
    · have hd := tpd (d := 10018) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10018 + 1: 7^2 | 400721+1.
      rw [show (2:ℕ) ^ 10018 = (2 ^ 200) ^ 50 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g400721 : 400721 ∈ P := S2 400721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 400721 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 400721 g400721 (by norm_num)
    · have hd := tpd (d := 10022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10022 + 1: 3^2 | 107+1.
      rw [show (2:ℕ) ^ 10022 = (2 ^ 200) ^ 50 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g60133 : 60133 ∈ P := S2 60133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 60133 (by norm_num))
      have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 60133 g60133 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)
    · have hd := tpd (d := 10078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10078 + 1: 11^2 | 4597+1.
      rw [show (2:ℕ) ^ 10078 = (2 ^ 200) ^ 50 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g524057 : 524057 ∈ P := S2 524057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 524057 (by norm_num))
      have g4597 : 4597 ∈ P := S1 4597 (by norm_num) (by norm_num) (hnz (by norm_num)) 524057 g524057 (by norm_num)
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 4597 g4597 (by norm_num)
    · have hd := tpd (d := 10102) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10102 + 1: 3 | 23+1 and 3 | 59+1.
      rw [show (2:ℕ) ^ 10102 = (2 ^ 200) ^ 50 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g181837 : 181837 ∈ P := S2 181837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 181837 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 181837 g181837 (by norm_num)
      have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 181837 g181837 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 59 g59 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10118) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10118 + 1: 3 | 202361+1 and 3 | 29+1.
      rw [show (2:ℕ) ^ 10118 = (2 ^ 200) ^ 50 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g202361 : 202361 ∈ P := S2 202361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 202361 (by norm_num))
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 202361 g202361 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 202361 g202361 29 g29 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10174) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10174 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 10174 = (2 ^ 200) ^ 50 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 50 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19757909 : 19757909 ∈ P := S2 19757909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19757909 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 19757909 g19757909 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c19 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 5088 ≤ q) (h2 : q < 5238)
    (hS : q ∉ ([5099, 5101, 5147, 5227, 5231] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 5088 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [5099, 5101, 5147, 5227, 5231].elem k || [5107, 5113, 5119, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5233, 5237].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 10214) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10214 + 1: 3^2 | 256031+1.
      rw [show (2:ℕ) ^ 10214 = (2 ^ 200) ^ 51 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7680929 : 7680929 ∈ P := S2 7680929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7680929 (by norm_num))
      have g256031 : 256031 ∈ P := S1 256031 (by norm_num) (by norm_num) (hnz (by norm_num)) 7680929 g7680929 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 256031 g256031 (by norm_num)
    · have hd := tpd (d := 10226) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10226 + 1: 7 | 306781+1 and 7 | 6033341+1.
      rw [show (2:ℕ) ^ 10226 = (2 ^ 200) ^ 51 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g306781 : 306781 ∈ P := S2 306781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 306781 (by norm_num))
      have g6033341 : 6033341 ∈ P := S2 6033341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6033341 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 306781 g306781 6033341 g6033341 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10238) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10238 + 1: 3 | 20477+1 and 3 | 1740461+1.
      rw [show (2:ℕ) ^ 10238 = (2 ^ 200) ^ 51 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20477 : 20477 ∈ P := S2 20477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20477 (by norm_num))
      have g1740461 : 1740461 ∈ P := S2 1740461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1740461 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20477 g20477 1740461 g1740461 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10306) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10306 + 1: 7^2 | 61837+1.
      rw [show (2:ℕ) ^ 10306 = (2 ^ 200) ^ 51 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g61837 : 61837 ∈ P := S2 61837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 61837 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 61837 g61837 (by norm_num)
    · have hd := tpd (d := 10334) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10334 + 1: 11 | 13227521+1 and 11 | 1519099+1.
      rw [show (2:ℕ) ^ 10334 = (2 ^ 200) ^ 51 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13227521 : 13227521 ∈ P := S2 13227521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13227521 (by norm_num))
      have g3038197 : 3038197 ∈ P := S2 3038197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3038197 (by norm_num))
      have g1519099 : 1519099 ∈ P := S1 1519099 (by norm_num) (by norm_num) (hnz (by norm_num)) 3038197 g3038197 (by norm_num)
      exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13227521 g13227521 1519099 g1519099 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10342) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10342 + 1: 7 | 186157+1 and 7 | 1923613+1.
      rw [show (2:ℕ) ^ 10342 = (2 ^ 200) ^ 51 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g186157 : 186157 ∈ P := S2 186157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 186157 (by norm_num))
      have g1923613 : 1923613 ∈ P := S2 1923613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1923613 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 186157 g186157 1923613 g1923613 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10358) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10358 + 1: 3^2 | 20717+1.
      rw [show (2:ℕ) ^ 10358 = (2 ^ 200) ^ 51 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20717 : 20717 ∈ P := S2 20717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20717 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20717 g20717 (by norm_num)
    · have hd := tpd (d := 10378) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10378 + 1: 3 | 41513+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 10378 = (2 ^ 200) ^ 51 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g41513 : 41513 ∈ P := S2 41513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41513 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 41513 g41513 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41513 g41513 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10394) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10394 + 1: 3^2 | 20789+1.
      rw [show (2:ℕ) ^ 10394 = (2 ^ 200) ^ 51 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 51 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20789 : 20789 ∈ P := S2 20789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20789 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20789 g20789 (by norm_num)
    · have hd := tpd (d := 10418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10418 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 10418 = (2 ^ 200) ^ 52 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g125017 : 125017 ∈ P := S2 125017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125017 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 125017 g125017 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 10466) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10466 + 1: 3^2 | 1061+1.
      rw [show (2:ℕ) ^ 10466 = (2 ^ 200) ^ 52 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313981 : 313981 ∈ P := S2 313981 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 313981 (by norm_num))
      have g4243 : 4243 ∈ P := S1 4243 (by norm_num) (by norm_num) (hnz (by norm_num)) 313981 g313981 (by norm_num)
      have g1061 : 1061 ∈ P := S1 1061 (by norm_num) (by norm_num) (hnz (by norm_num)) 4243 g4243 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1061 g1061 (by norm_num)
    · have hd := tpd (d := 10474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10474 + 1: 3 | 41897+1 and 3 | 24551057+1.
      rw [show (2:ℕ) ^ 10474 = (2 ^ 200) ^ 52 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g41897 : 41897 ∈ P := S2 41897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41897 (by norm_num))
      have g24551057 : 24551057 ∈ P := S2 24551057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24551057 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41897 g41897 24551057 g24551057 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c20 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 5238 ≤ q) (h2 : q < 5388)
    (hS : q ∉ ([5261, 5279, 5303, 5323, 5333, 5381] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 5238 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [5261, 5279, 5303, 5323, 5333, 5381].elem k || [5273, 5281, 5297, 5309, 5347, 5351, 5387].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 10546) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10546 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 10546 = (2 ^ 200) ^ 52 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4176217 : 4176217 ∈ P := S2 4176217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4176217 (by norm_num))
      have g2088109 : 2088109 ∈ P := S1 2088109 (by norm_num) (by norm_num) (hnz (by norm_num)) 4176217 g4176217 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2088109 g2088109 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 10562) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10562 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 10562 = (2 ^ 200) ^ 52 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g211241 : 211241 ∈ P := S2 211241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 211241 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 211241 g211241 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 10594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10594 + 1: 3^2 | 494387+1.
      rw [show (2:ℕ) ^ 10594 = (2 ^ 200) ^ 52 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 52 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2966321 : 2966321 ∈ P := S2 2966321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2966321 (by norm_num))
      have g494387 : 494387 ∈ P := S1 494387 (by norm_num) (by norm_num) (hnz (by norm_num)) 2966321 g2966321 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 494387 g494387 (by norm_num)
    · have hd := tpd (d := 10618) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10618 + 1: 3 | 361013+1 and 3 | 1380341+1.
      rw [show (2:ℕ) ^ 10618 = (2 ^ 200) ^ 53 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g361013 : 361013 ∈ P := S2 361013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 361013 (by norm_num))
      have g1380341 : 1380341 ∈ P := S2 1380341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1380341 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 361013 g361013 1380341 g1380341 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10694 + 1: 3 | 149717+1 and 3 | 24953+1.
      rw [show (2:ℕ) ^ 10694 = (2 ^ 200) ^ 53 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g149717 : 149717 ∈ P := S2 149717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 149717 (by norm_num))
      have g24953 : 24953 ∈ P := S1 24953 (by norm_num) (by norm_num) (hnz (by norm_num)) 149717 g149717 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 149717 g149717 24953 g24953 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10702) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10702 + 1: 157 | 313+1 and 157 | 10209709+1.
      rw [show (2:ℕ) ^ 10702 = (2 ^ 200) ^ 53 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g10209709 : 10209709 ∈ P := S2 10209709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10209709 (by norm_num))
      exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 10209709 g10209709 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10774) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10774 + 1: 7 | 129289+1 and 7 | 581797+1.
      rw [show (2:ℕ) ^ 10774 = (2 ^ 200) ^ 53 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 53 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g129289 : 129289 ∈ P := S2 129289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 129289 (by norm_num))
      have g581797 : 581797 ∈ P := S2 581797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 581797 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 129289 g129289 581797 g581797 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c21 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 5388 ≤ q) (h2 : q < 5538)
    (hS : q ∉ ([5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 5388 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519].elem k || [5407, 5417, 5431, 5441, 5443, 5449, 5477, 5483, 5501, 5503, 5507, 5521, 5527, 5531].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 10814) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10814 + 1: 13 | 1018679+1 and 13 | 6618169+1.
      rw [show (2:ℕ) ^ 10814 = (2 ^ 200) ^ 54 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10186789 : 10186789 ∈ P := S2 10186789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10186789 (by norm_num))
      have g1018679 : 1018679 ∈ P := S1 1018679 (by norm_num) (by norm_num) (hnz (by norm_num)) 10186789 g10186789 (by norm_num)
      have g13236337 : 13236337 ∈ P := S2 13236337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13236337 (by norm_num))
      have g6618169 : 6618169 ∈ P := S1 6618169 (by norm_num) (by norm_num) (hnz (by norm_num)) 13236337 g13236337 (by norm_num)
      exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1018679 g1018679 6618169 g6618169 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10834) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10834 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 10834 = (2 ^ 200) ^ 54 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g585037 : 585037 ∈ P := S2 585037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 585037 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 585037 g585037 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 10862) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10862 + 1: 3^2 | 1194821+1.
      rw [show (2:ℕ) ^ 10862 = (2 ^ 200) ^ 54 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1194821 : 1194821 ∈ P := S2 1194821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1194821 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1194821 g1194821 (by norm_num)
    · have hd := tpd (d := 10882) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10882 + 1: 7 | 12144313+1 and 7 | 13+1.
      rw [show (2:ℕ) ^ 10882 = (2 ^ 200) ^ 54 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12144313 : 12144313 ∈ P := S2 12144313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12144313 (by norm_num))
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 12144313 g12144313 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12144313 g12144313 13 g13 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10886) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10886 + 1: 3 | 21773+1 and 3 | 191+1.
      rw [show (2:ℕ) ^ 10886 = (2 ^ 200) ^ 54 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g21773 : 21773 ∈ P := S2 21773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21773 (by norm_num))
      have g191 : 191 ∈ P := S1 191 (by norm_num) (by norm_num) (hnz (by norm_num)) 21773 g21773 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21773 g21773 191 g191 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 10898) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10898 + 1: 3^2 | 610289+1.
      rw [show (2:ℕ) ^ 10898 = (2 ^ 200) ^ 54 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g610289 : 610289 ∈ P := S2 610289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 610289 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 610289 g610289 (by norm_num)
    · have hd := tpd (d := 10954) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10954 + 1: 11^2 | 23473+1.
      rw [show (2:ℕ) ^ 10954 = (2 ^ 200) ^ 54 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g328621 : 328621 ∈ P := S2 328621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 328621 (by norm_num))
      have g23473 : 23473 ∈ P := S1 23473 (by norm_num) (by norm_num) (hnz (by norm_num)) 328621 g328621 (by norm_num)
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 23473 g23473 (by norm_num)
    · have hd := tpd (d := 10966) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^10966 + 1: 7^2 | 109661+1.
      rw [show (2:ℕ) ^ 10966 = (2 ^ 200) ^ 54 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 54 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g109661 : 109661 ∈ P := S2 109661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109661 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 109661 g109661 (by norm_num)
    · have hd := tpd (d := 11002) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11002 + 1: 3 | 23+1 and 3 | 97583+1.
      rw [show (2:ℕ) ^ 11002 = (2 ^ 200) ^ 55 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4488817 : 4488817 ∈ P := S2 4488817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4488817 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 4488817 g4488817 (by norm_num)
      have g97583 : 97583 ∈ P := S1 97583 (by norm_num) (by norm_num) (hnz (by norm_num)) 4488817 g4488817 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 97583 g97583 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11006) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11006 + 1: 3^2 | 22013+1.
      rw [show (2:ℕ) ^ 11006 = (2 ^ 200) ^ 55 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g22013 : 22013 ∈ P := S2 22013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22013 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22013 g22013 (by norm_num)
    · have hd := tpd (d := 11014) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11014 + 1: 3 | 18415409+1 and 3 | 13217+1.
      rw [show (2:ℕ) ^ 11014 = (2 ^ 200) ^ 55 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g18415409 : 18415409 ∈ P := S2 18415409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18415409 (by norm_num))
      have g132169 : 132169 ∈ P := S2 132169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132169 (by norm_num))
      have g13217 : 13217 ∈ P := S1 13217 (by norm_num) (by norm_num) (hnz (by norm_num)) 132169 g132169 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18415409 g18415409 13217 g13217 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11042) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11042 + 1: 3 | 11+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 11042 = (2 ^ 200) ^ 55 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g530017 : 530017 ∈ P := S2 530017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 530017 (by norm_num))
      have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 530017 g530017 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
      have g6163 : 6163 ∈ P := S1 6163 (by norm_num) (by norm_num) (hnz (by norm_num)) 530017 g530017 (by norm_num)
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 6163 g6163 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11054) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11054 + 1: 3^2 | 884321+1.
      rw [show (2:ℕ) ^ 11054 = (2 ^ 200) ^ 55 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g884321 : 884321 ∈ P := S2 884321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 884321 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 884321 g884321 (by norm_num)
    · have hd := tpd (d := 11062) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11062 + 1: 3 | 44249+1 and 3 | 3296477+1.
      rw [show (2:ℕ) ^ 11062 = (2 ^ 200) ^ 55 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g44249 : 44249 ∈ P := S2 44249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44249 (by norm_num))
      have g3296477 : 3296477 ∈ P := S2 3296477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3296477 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 44249 g44249 3296477 g3296477 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c22 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 5538 ≤ q) (h2 : q < 5688)
    (hS : q ∉ ([5623, 5641, 5647] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 5538 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [5623, 5641, 5647].elem k || [5557, 5563, 5569, 5573, 5581, 5591, 5639, 5651, 5653, 5657, 5659, 5669, 5683].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 11114) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11114 + 1: 3^2 | 22229+1.
      rw [show (2:ℕ) ^ 11114 = (2 ^ 200) ^ 55 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g22229 : 22229 ∈ P := S2 22229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22229 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22229 g22229 (by norm_num)
    · have hd := tpd (d := 11126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11126 + 1: 3^2 | 89009+1.
      rw [show (2:ℕ) ^ 11126 = (2 ^ 200) ^ 55 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g89009 : 89009 ∈ P := S2 89009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 89009 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 89009 g89009 (by norm_num)
    · have hd := tpd (d := 11138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11138 + 1: 79 | 157+1 and 79 | 22277+1.
      rw [show (2:ℕ) ^ 11138 = (2 ^ 200) ^ 55 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g22277 : 22277 ∈ P := S2 22277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22277 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 22277 g22277 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11146) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11146 + 1: 3^2 | 8671589+1.
      rw [show (2:ℕ) ^ 11146 = (2 ^ 200) ^ 55 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8671589 : 8671589 ∈ P := S2 8671589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8671589 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8671589 g8671589 (by norm_num)
    · have hd := tpd (d := 11162) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11162 + 1: 3^2 | 491129+1.
      rw [show (2:ℕ) ^ 11162 = (2 ^ 200) ^ 55 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g491129 : 491129 ∈ P := S2 491129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 491129 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 491129 g491129 (by norm_num)
    · have hd := tpd (d := 11182) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11182 + 1: 3^2 | 44729+1.
      rw [show (2:ℕ) ^ 11182 = (2 ^ 200) ^ 55 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 55 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g44729 : 44729 ∈ P := S2 44729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44729 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 44729 g44729 (by norm_num)
    · have hd := tpd (d := 11278) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11278 + 1: 3 | 167+1 and 3 | 1013+1.
      rw [show (2:ℕ) ^ 11278 = (2 ^ 200) ^ 56 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g338341 : 338341 ∈ P := S2 338341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 338341 (by norm_num))
      have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 338341 g338341 (by norm_num)
      have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 338341 g338341 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 1013 g1013 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11302) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11302 + 1: 3^2 | 5809229+1.
      rw [show (2:ℕ) ^ 11302 = (2 ^ 200) ^ 56 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5809229 : 5809229 ∈ P := S2 5809229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5809229 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5809229 g5809229 (by norm_num)
    · have hd := tpd (d := 11306) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11306 + 1: 3 | 22613+1 and 3 | 41+1.
      rw [show (2:ℕ) ^ 11306 = (2 ^ 200) ^ 56 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g22613 : 22613 ∈ P := S2 22613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22613 (by norm_num))
      have g7326289 : 7326289 ∈ P := S2 7326289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7326289 (by norm_num))
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 7326289 g7326289 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22613 g22613 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11314) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11314 + 1: 3 | 19052777+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 11314 = (2 ^ 200) ^ 56 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19052777 : 19052777 ∈ P := S2 19052777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19052777 (by norm_num))
      have g203653 : 203653 ∈ P := S2 203653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 203653 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 203653 g203653 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19052777 g19052777 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11318) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11318 + 1: 7^2 | 22637+1.
      rw [show (2:ℕ) ^ 11318 = (2 ^ 200) ^ 56 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g22637 : 22637 ∈ P := S2 22637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22637 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 22637 g22637 (by norm_num)
    · have hd := tpd (d := 11338) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11338 + 1: 3 | 385493+1 and 3 | 1065773+1.
      rw [show (2:ℕ) ^ 11338 = (2 ^ 200) ^ 56 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g385493 : 385493 ∈ P := S2 385493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 385493 (by norm_num))
      have g1065773 : 1065773 ∈ P := S2 1065773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1065773 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 385493 g385493 1065773 g1065773 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11366) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11366 + 1: 79 | 157+1 and 79 | 12752653+1.
      rw [show (2:ℕ) ^ 11366 = (2 ^ 200) ^ 56 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g12752653 : 12752653 ∈ P := S2 12752653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12752653 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 12752653 g12752653 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c23 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 5688 ≤ q) (h2 : q < 5838)
    (hS : q ∉ ([5689, 5741, 5801, 5813, 5827] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 5688 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [5689, 5741, 5801, 5813, 5827].elem k || [5693, 5701, 5711, 5717, 5737, 5743, 5749, 5779, 5783, 5791, 5807, 5821].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 11386) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11386 + 1: 3 | 318809+1 and 3 | 2657+1.
      rw [show (2:ℕ) ^ 11386 = (2 ^ 200) ^ 56 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 56 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g318809 : 318809 ∈ P := S2 318809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 318809 (by norm_num))
      have g10627 : 10627 ∈ P := S1 10627 (by norm_num) (by norm_num) (hnz (by norm_num)) 318809 g318809 (by norm_num)
      have g2657 : 2657 ∈ P := S1 2657 (by norm_num) (by norm_num) (hnz (by norm_num)) 10627 g10627 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 318809 g318809 2657 g2657 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11402) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11402 + 1: 313 | 1+5^4 and 313 | 159629+1.
      rw [show (2:ℕ) ^ 11402 = (2 ^ 200) ^ 57 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g159629 : 159629 ∈ P := S2 159629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 159629 (by norm_num))
      exact S8 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 159629 g159629 (by norm_num)
    · have hd := tpd (d := 11422) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11422 + 1: 7 | 411193+1 and 7 | 2809813+1.
      rw [show (2:ℕ) ^ 11422 = (2 ^ 200) ^ 57 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g411193 : 411193 ∈ P := S2 411193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 411193 (by norm_num))
      have g2809813 : 2809813 ∈ P := S2 2809813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2809813 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 411193 g411193 2809813 g2809813 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11434) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11434 + 1: 3 | 13721+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 11434 = (2 ^ 200) ^ 57 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g137209 : 137209 ∈ P := S2 137209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 137209 (by norm_num))
      have g13721 : 13721 ∈ P := S1 13721 (by norm_num) (by norm_num) (hnz (by norm_num)) 137209 g137209 (by norm_num)
      have g2287 : 2287 ∈ P := S1 2287 (by norm_num) (by norm_num) (hnz (by norm_num)) 13721 g13721 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2287 g2287 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13721 g13721 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11474 + 1: 13^2 | 337+1.
      rw [show (2:ℕ) ^ 11474 = (2 ^ 200) ^ 57 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g481909 : 481909 ∈ P := S2 481909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 481909 (by norm_num))
      have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 481909 g481909 (by norm_num)
      exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
    · have hd := tpd (d := 11486) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11486 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 11486 = (2 ^ 200) ^ 57 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g68917 : 68917 ∈ P := S2 68917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 68917 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 68917 g68917 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 11498) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11498 + 1: 3 | 229961+1 and 3 | 38327+1.
      rw [show (2:ℕ) ^ 11498 = (2 ^ 200) ^ 57 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g229961 : 229961 ∈ P := S2 229961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 229961 (by norm_num))
      have g38327 : 38327 ∈ P := S1 38327 (by norm_num) (by norm_num) (hnz (by norm_num)) 229961 g229961 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 229961 g229961 38327 g38327 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11558) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11558 + 1: 3^2 | 449+1.
      rw [show (2:ℕ) ^ 11558 = (2 ^ 200) ^ 57 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2773921 : 2773921 ∈ P := S2 2773921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2773921 (by norm_num))
      have g449 : 449 ∈ P := S1 449 (by norm_num) (by norm_num) (hnz (by norm_num)) 2773921 g2773921 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 449 g449 (by norm_num)
    · have hd := tpd (d := 11566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11566 + 1: 3 | 31135673+1 and 3 | 101+1.
      rw [show (2:ℕ) ^ 11566 = (2 ^ 200) ^ 57 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31135673 : 31135673 ∈ P := S2 31135673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31135673 (by norm_num))
      have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 31135673 g31135673 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 31135673 g31135673 101 g101 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11582) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11582 + 1: 3^2 | 15443+1.
      rw [show (2:ℕ) ^ 11582 = (2 ^ 200) ^ 57 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 57 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g92657 : 92657 ∈ P := S2 92657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92657 (by norm_num))
      have g15443 : 15443 ∈ P := S1 15443 (by norm_num) (by norm_num) (hnz (by norm_num)) 92657 g92657 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 15443 g15443 (by norm_num)
    · have hd := tpd (d := 11614) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11614 + 1: 3^2 | 46457+1.
      rw [show (2:ℕ) ^ 11614 = (2 ^ 200) ^ 58 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g46457 : 46457 ∈ P := S2 46457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46457 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 46457 g46457 (by norm_num)
    · have hd := tpd (d := 11642) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11642 + 1: 3^2 | 791657+1.
      rw [show (2:ℕ) ^ 11642 = (2 ^ 200) ^ 58 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g791657 : 791657 ∈ P := S2 791657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 791657 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 791657 g791657 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c24 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 5838 ≤ q) (h2 : q < 5988)
    (hS : q ∉ ([5867, 5903, 5939, 5981, 5987] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 5838 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [5867, 5903, 5939, 5981, 5987].elem k || [5839, 5843, 5849, 5851, 5857, 5861, 5869, 5879, 5881, 5897, 5923, 5927, 5953].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 11678) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11678 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 11678 = (2 ^ 200) ^ 58 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g23357 : 23357 ∈ P := S2 23357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23357 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 23357 g23357 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 11686) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11686 + 1: 3^2 | 20871197+1.
      rw [show (2:ℕ) ^ 11686 = (2 ^ 200) ^ 58 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g20871197 : 20871197 ∈ P := S2 20871197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20871197 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 20871197 g20871197 (by norm_num)
    · have hd := tpd (d := 11698) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11698 + 1: 3 | 608297+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 11698 = (2 ^ 200) ^ 58 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g608297 : 608297 ∈ P := S2 608297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 608297 (by norm_num))
      have g101383 : 101383 ∈ P := S1 101383 (by norm_num) (by norm_num) (hnz (by norm_num)) 608297 g608297 (by norm_num)
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 101383 g101383 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 608297 g608297 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11702) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11702 + 1: 3^2 | 683+1.
      rw [show (2:ℕ) ^ 11702 = (2 ^ 200) ^ 58 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g351061 : 351061 ∈ P := S2 351061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 351061 (by norm_num))
      have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 351061 g351061 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
    · have hd := tpd (d := 11714) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11714 + 1: 3^2 | 163997+1.
      rw [show (2:ℕ) ^ 11714 = (2 ^ 200) ^ 58 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g163997 : 163997 ∈ P := S2 163997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163997 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 163997 g163997 (by norm_num)
    · have hd := tpd (d := 11722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11722 + 1: 13^2 | 8768057+1.
      rw [show (2:ℕ) ^ 11722 = (2 ^ 200) ^ 58 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8768057 : 8768057 ∈ P := S2 8768057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8768057 (by norm_num))
      exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 8768057 g8768057 (by norm_num)
    · have hd := tpd (d := 11738) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11738 + 1: 3 | 7043+1 and 3 | 587+1.
      rw [show (2:ℕ) ^ 11738 = (2 ^ 200) ^ 58 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g70429 : 70429 ∈ P := S2 70429 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70429 (by norm_num))
      have g7043 : 7043 ∈ P := S1 7043 (by norm_num) (by norm_num) (hnz (by norm_num)) 70429 g70429 (by norm_num)
      have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 7043 g7043 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7043 g7043 587 g587 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11758) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11758 + 1: 3^2 | 112877+1.
      rw [show (2:ℕ) ^ 11758 = (2 ^ 200) ^ 58 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1128769 : 1128769 ∈ P := S2 1128769 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1128769 (by norm_num))
      have g112877 : 112877 ∈ P := S1 112877 (by norm_num) (by norm_num) (hnz (by norm_num)) 1128769 g1128769 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 112877 g112877 (by norm_num)
    · have hd := tpd (d := 11762) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11762 + 1: 3 | 1152677+1 and 3 | 2211257+1.
      rw [show (2:ℕ) ^ 11762 = (2 ^ 200) ^ 58 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1152677 : 1152677 ∈ P := S2 1152677 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1152677 (by norm_num))
      have g2211257 : 2211257 ∈ P := S2 2211257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2211257 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1152677 g1152677 2211257 g2211257 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11794) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11794 + 1: 13^2 | 337+1.
      rw [show (2:ℕ) ^ 11794 = (2 ^ 200) ^ 58 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 58 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g141529 : 141529 ∈ P := S2 141529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 141529 (by norm_num))
      have g14153 : 14153 ∈ P := S1 14153 (by norm_num) (by norm_num) (hnz (by norm_num)) 141529 g141529 (by norm_num)
      have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 14153 g14153 (by norm_num)
      exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)
    · have hd := tpd (d := 11846) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11846 + 1: 3^2 | 63179+1.
      rw [show (2:ℕ) ^ 11846 = (2 ^ 200) ^ 59 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g379073 : 379073 ∈ P := S2 379073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 379073 (by norm_num))
      have g63179 : 63179 ∈ P := S1 63179 (by norm_num) (by norm_num) (hnz (by norm_num)) 379073 g379073 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 63179 g63179 (by norm_num)
    · have hd := tpd (d := 11854) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11854 + 1: 3 | 47417+1 and 3 | 113+1.
      rw [show (2:ℕ) ^ 11854 = (2 ^ 200) ^ 59 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g47417 : 47417 ∈ P := S2 47417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47417 (by norm_num))
      have g1129 : 1129 ∈ P := S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) 47417 g47417 (by norm_num)
      have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 1129 g1129 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47417 g47417 113 g113 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 11906) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^11906 + 1: 3^2 | 23813+1.
      rw [show (2:ℕ) ^ 11906 = (2 ^ 200) ^ 59 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 59 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g23813 : 23813 ∈ P := S2 23813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23813 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23813 g23813 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c25 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 5988 ≤ q) (h2 : q < 6138)
    (hS : q ∉ ([6011, 6067] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 5988 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [6011, 6067].elem k || [6007, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 12014) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12014 + 1: 3^2 | 24029+1.
      rw [show (2:ℕ) ^ 12014 = (2 ^ 200) ^ 60 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g24029 : 24029 ∈ P := S2 24029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24029 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24029 g24029 (by norm_num)
    · have hd := tpd (d := 12058) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12058 + 1: 3 | 265277+1 and 3 | 4823201+1.
      rw [show (2:ℕ) ^ 12058 = (2 ^ 200) ^ 60 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g265277 : 265277 ∈ P := S2 265277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 265277 (by norm_num))
      have g4823201 : 4823201 ∈ P := S2 4823201 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4823201 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 265277 g265277 4823201 g4823201 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12074) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12074 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 12074 = (2 ^ 200) ^ 60 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g362221 : 362221 ∈ P := S2 362221 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 362221 (by norm_num))
      have g25873 : 25873 ∈ P := S1 25873 (by norm_num) (by norm_num) (hnz (by norm_num)) 362221 g362221 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 25873 g25873 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 12086) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12086 + 1: 3 | 23+1 and 3 | 44771+1.
      rw [show (2:ℕ) ^ 12086 = (2 ^ 200) ^ 60 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g41189089 : 41189089 ∈ P := S2 41189089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41189089 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 41189089 g41189089 (by norm_num)
      have g179083 : 179083 ∈ P := S1 179083 (by norm_num) (by norm_num) (hnz (by norm_num)) 41189089 g41189089 (by norm_num)
      have g44771 : 44771 ∈ P := S1 44771 (by norm_num) (by norm_num) (hnz (by norm_num)) 179083 g179083 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 44771 g44771 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12094) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12094 + 1: 7 | 13+1 and 7 | 41+1.
      rw [show (2:ℕ) ^ 12094 = (2 ^ 200) ^ 60 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1015897 : 1015897 ∈ P := S2 1015897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1015897 (by norm_num))
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1015897 g1015897 (by norm_num)
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1015897 g1015897 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12106) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12106 + 1: 3^2 | 5423489+1.
      rw [show (2:ℕ) ^ 12106 = (2 ^ 200) ^ 60 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5423489 : 5423489 ∈ P := S2 5423489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5423489 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5423489 g5423489 (by norm_num)
    · have hd := tpd (d := 12146) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12146 + 1: 79 | 157+1 and 79 | 97169+1.
      rw [show (2:ℕ) ^ 12146 = (2 ^ 200) ^ 60 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g97169 : 97169 ∈ P := S2 97169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 97169 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 97169 g97169 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12158) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12158 + 1: 3^2 | 24317+1.
      rw [show (2:ℕ) ^ 12158 = (2 ^ 200) ^ 60 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g24317 : 24317 ∈ P := S2 24317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24317 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24317 g24317 (by norm_num)
    · have hd := tpd (d := 12178) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12178 + 1: 3 | 7501649+1 and 3 | 31833293+1.
      rw [show (2:ℕ) ^ 12178 = (2 ^ 200) ^ 60 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7501649 : 7501649 ∈ P := S2 7501649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7501649 (by norm_num))
      have g31833293 : 31833293 ∈ P := S2 31833293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31833293 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7501649 g7501649 31833293 g31833293 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12182) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12182 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 12182 = (2 ^ 200) ^ 60 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 60 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7163017 : 7163017 ∈ P := S2 7163017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7163017 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 7163017 g7163017 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 12202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12202 + 1: 3^2 | 21646349+1.
      rw [show (2:ℕ) ^ 12202 = (2 ^ 200) ^ 61 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g21646349 : 21646349 ∈ P := S2 21646349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21646349 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 21646349 g21646349 (by norm_num)
    · have hd := tpd (d := 12226) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12226 + 1: 3^2 | 809+1.
      rw [show (2:ℕ) ^ 12226 = (2 ^ 200) ^ 61 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1956161 : 1956161 ∈ P := S2 1956161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1956161 (by norm_num))
      have g809 : 809 ∈ P := S1 809 (by norm_num) (by norm_num) (hnz (by norm_num)) 1956161 g1956161 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 809 g809 (by norm_num)
    · have hd := tpd (d := 12242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12242 + 1: 3 | 905909+1 and 3 | 2889113+1.
      rw [show (2:ℕ) ^ 12242 = (2 ^ 200) ^ 61 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g905909 : 905909 ∈ P := S2 905909 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 905909 (by norm_num))
      have g2889113 : 2889113 ∈ P := S2 2889113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2889113 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 905909 g905909 2889113 g2889113 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12262) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12262 + 1: 3^2 | 1152629+1.
      rw [show (2:ℕ) ^ 12262 = (2 ^ 200) ^ 61 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1152629 : 1152629 ∈ P := S2 1152629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1152629 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1152629 g1152629 (by norm_num)
    · have hd := tpd (d := 12266) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12266 + 1: 3^2 | 24533+1.
      rw [show (2:ℕ) ^ 12266 = (2 ^ 200) ^ 61 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g24533 : 24533 ∈ P := S2 24533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24533 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24533 g24533 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c26 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 6138 ≤ q) (h2 : q < 6288)
    (hS : q ∉ ([6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 6138 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287].elem k || [6143, 6151, 6197, 6203, 6229, 6247, 6257, 6271, 6277].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 12286) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12286 + 1: 3 | 6241289+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 12286 = (2 ^ 200) ^ 61 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6241289 : 6241289 ∈ P := S2 6241289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6241289 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6241289 g6241289 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6241289 g6241289 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12302) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12302 + 1: 3 | 11+1 and 3 | 4793+1.
      rw [show (2:ℕ) ^ 12302 = (2 ^ 200) ^ 61 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g738121 : 738121 ∈ P := S2 738121 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 738121 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 738121 g738121 (by norm_num)
      have g4793 : 4793 ∈ P := S1 4793 (by norm_num) (by norm_num) (hnz (by norm_num)) 738121 g738121 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 4793 g4793 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12394) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12394 + 1: 3 | 347033+1 and 3 | 32472281+1.
      rw [show (2:ℕ) ^ 12394 = (2 ^ 200) ^ 61 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 61 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g347033 : 347033 ∈ P := S2 347033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 347033 (by norm_num))
      have g32472281 : 32472281 ∈ P := S2 32472281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32472281 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 347033 g347033 32472281 g32472281 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12406) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12406 + 1: 3 | 47+1 and 3 | 947+1.
      rw [show (2:ℕ) ^ 12406 = (2 ^ 200) ^ 62 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g39078901 : 39078901 ∈ P := S2 39078901 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 39078901 (by norm_num))
      have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 39078901 g39078901 (by norm_num)
      have g947 : 947 ∈ P := S1 947 (by norm_num) (by norm_num) (hnz (by norm_num)) 39078901 g39078901 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47 g47 947 g947 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12458 + 1: 3 | 24917+1 and 3 | 174413+1.
      rw [show (2:ℕ) ^ 12458 = (2 ^ 200) ^ 62 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g24917 : 24917 ∈ P := S2 24917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24917 (by norm_num))
      have g174413 : 174413 ∈ P := S2 174413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174413 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24917 g24917 174413 g174413 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12494) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12494 + 1: 7^2 | 24989+1.
      rw [show (2:ℕ) ^ 12494 = (2 ^ 200) ^ 62 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g24989 : 24989 ∈ P := S2 24989 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24989 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 24989 g24989 (by norm_num)
    · have hd := tpd (d := 12514) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12514 + 1: 3 | 125141+1 and 3 | 15017+1.
      rw [show (2:ℕ) ^ 12514 = (2 ^ 200) ^ 62 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g125141 : 125141 ∈ P := S2 125141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125141 (by norm_num))
      have g150169 : 150169 ∈ P := S2 150169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 150169 (by norm_num))
      have g15017 : 15017 ∈ P := S1 15017 (by norm_num) (by norm_num) (hnz (by norm_num)) 150169 g150169 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 125141 g125141 15017 g15017 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12542) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12542 + 1: 3^2 | 3110417+1.
      rw [show (2:ℕ) ^ 12542 = (2 ^ 200) ^ 62 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3110417 : 3110417 ∈ P := S2 3110417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3110417 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3110417 g3110417 (by norm_num)
    · have hd := tpd (d := 12554) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12554 + 1: 3^2 | 251081+1.
      rw [show (2:ℕ) ^ 12554 = (2 ^ 200) ^ 62 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 62 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g251081 : 251081 ∈ P := S2 251081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 251081 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251081 g251081 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c27 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 6288 ≤ q) (h2 : q < 6438)
    (hS : q ∉ ([6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 6288 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421].elem k || [6317, 6329, 6337, 6343, 6359, 6361, 6367, 6379, 6389, 6427].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 12634) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12634 + 1: 3^2 | 126341+1.
      rw [show (2:ℕ) ^ 12634 = (2 ^ 200) ^ 63 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g126341 : 126341 ∈ P := S2 126341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 126341 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 126341 g126341 (by norm_num)
    · have hd := tpd (d := 12658) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12658 + 1: 3 | 1949333+1 and 3 | 2708813+1.
      rw [show (2:ℕ) ^ 12658 = (2 ^ 200) ^ 63 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1949333 : 1949333 ∈ P := S2 1949333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1949333 (by norm_num))
      have g2708813 : 2708813 ∈ P := S2 2708813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2708813 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1949333 g1949333 2708813 g2708813 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12674) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12674 + 1: 13^2 | 25349+1.
      rw [show (2:ℕ) ^ 12674 = (2 ^ 200) ^ 63 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g25349 : 25349 ∈ P := S2 25349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25349 (by norm_num))
      exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 25349 g25349 (by norm_num)
    · have hd := tpd (d := 12686) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12686 + 1: 3^2 | 14563529+1.
      rw [show (2:ℕ) ^ 12686 = (2 ^ 200) ^ 63 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g14563529 : 14563529 ∈ P := S2 14563529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14563529 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14563529 g14563529 (by norm_num)
    · have hd := tpd (d := 12718) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12718 + 1: 3 | 50873+1 and 3 | 137+1.
      rw [show (2:ℕ) ^ 12718 = (2 ^ 200) ^ 63 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g50873 : 50873 ∈ P := S2 50873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 50873 (by norm_num))
      have g152617 : 152617 ∈ P := S2 152617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 152617 (by norm_num))
      have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 152617 g152617 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 50873 g50873 137 g137 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12722 + 1: 3 | 1607+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 12722 = (2 ^ 200) ^ 63 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g305329 : 305329 ∈ P := S2 305329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 305329 (by norm_num))
      have g1607 : 1607 ∈ P := S1 1607 (by norm_num) (by norm_num) (hnz (by norm_num)) 305329 g305329 (by norm_num)
      have g76333 : 76333 ∈ P := S2 76333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 76333 (by norm_num))
      have g38167 : 38167 ∈ P := S1 38167 (by norm_num) (by norm_num) (hnz (by norm_num)) 76333 g76333 (by norm_num)
      have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 38167 g38167 (by norm_num)
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 367 g367 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1607 g1607 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12734 + 1: 3^2 | 25469+1.
      rw [show (2:ℕ) ^ 12734 = (2 ^ 200) ^ 63 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g25469 : 25469 ∈ P := S2 25469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25469 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 25469 g25469 (by norm_num)
    · have hd := tpd (d := 12758) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12758 + 1: 3^2 | 178613+1.
      rw [show (2:ℕ) ^ 12758 = (2 ^ 200) ^ 63 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g178613 : 178613 ∈ P := S2 178613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 178613 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 178613 g178613 (by norm_num)
    · have hd := tpd (d := 12778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12778 + 1: 3^2 | 8637929+1.
      rw [show (2:ℕ) ^ 12778 = (2 ^ 200) ^ 63 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 63 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8637929 : 8637929 ∈ P := S2 8637929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8637929 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8637929 g8637929 (by norm_num)
    · have hd := tpd (d := 12854) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12854 + 1: 3 | 6272753+1 and 3 | 14062277+1.
      rw [show (2:ℕ) ^ 12854 = (2 ^ 200) ^ 64 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6272753 : 6272753 ∈ P := S2 6272753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6272753 (by norm_num))
      have g14062277 : 14062277 ∈ P := S2 14062277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14062277 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6272753 g6272753 14062277 g14062277 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c28 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 6438 ≤ q) (h2 : q < 6588)
    (hS : q ∉ ([6469, 6529, 6551, 6553, 6563, 6569, 6581] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 6438 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [6469, 6529, 6551, 6553, 6563, 6569, 6581].elem k || [6449, 6451, 6473, 6481, 6491, 6521, 6547, 6571, 6577].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 12898) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12898 + 1: 3 | 1986293+1 and 3 | 59+1.
      rw [show (2:ℕ) ^ 12898 = (2 ^ 200) ^ 64 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1986293 : 1986293 ∈ P := S2 1986293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1986293 (by norm_num))
      have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1986293 g1986293 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1986293 g1986293 59 g59 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12902 + 1: 3 | 490277+1 and 3 | 41+1.
      rw [show (2:ℕ) ^ 12902 = (2 ^ 200) ^ 64 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g490277 : 490277 ∈ P := S2 490277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 490277 (by norm_num))
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 490277 g490277 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 490277 g490277 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12946) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12946 + 1: 3 | 129461+1 and 3 | 83+1.
      rw [show (2:ℕ) ^ 12946 = (2 ^ 200) ^ 64 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g129461 : 129461 ∈ P := S2 129461 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 129461 (by norm_num))
      have g21577 : 21577 ∈ P := S1 21577 (by norm_num) (by norm_num) (hnz (by norm_num)) 129461 g129461 (by norm_num)
      have g10789 : 10789 ∈ P := S1 10789 (by norm_num) (by norm_num) (hnz (by norm_num)) 21577 g21577 (by norm_num)
      have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 10789 g10789 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 129461 g129461 83 g83 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12962) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12962 + 1: 7 | 648101+1 and 7 | 13+1.
      rw [show (2:ℕ) ^ 12962 = (2 ^ 200) ^ 64 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g648101 : 648101 ∈ P := S2 648101 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 648101 (by norm_num))
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 648101 g648101 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 648101 g648101 13 g13 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 12982) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^12982 + 1: 3^2 | 51929+1.
      rw [show (2:ℕ) ^ 12982 = (2 ^ 200) ^ 64 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 64 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g51929 : 51929 ∈ P := S2 51929 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51929 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 51929 g51929 (by norm_num)
    · have hd := tpd (d := 13042) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13042 + 1: 3^2 | 99989+1.
      rw [show (2:ℕ) ^ 13042 = (2 ^ 200) ^ 65 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g599933 : 599933 ∈ P := S2 599933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 599933 (by norm_num))
      have g99989 : 99989 ∈ P := S1 99989 (by norm_num) (by norm_num) (hnz (by norm_num)) 599933 g599933 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 99989 g99989 (by norm_num)
    · have hd := tpd (d := 13094) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13094 + 1: 3^2 | 26189+1.
      rw [show (2:ℕ) ^ 13094 = (2 ^ 200) ^ 65 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g26189 : 26189 ∈ P := S2 26189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26189 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26189 g26189 (by norm_num)
    · have hd := tpd (d := 13142) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13142 + 1: 3^2 | 34405757+1.
      rw [show (2:ℕ) ^ 13142 = (2 ^ 200) ^ 65 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g34405757 : 34405757 ∈ P := S2 34405757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34405757 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34405757 g34405757 (by norm_num)
    · have hd := tpd (d := 13154) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13154 + 1: 3^2 | 184157+1.
      rw [show (2:ℕ) ^ 13154 = (2 ^ 200) ^ 65 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g184157 : 184157 ∈ P := S2 184157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 184157 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 184157 g184157 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c29 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 6588 ≤ q) (h2 : q < 6738)
    (hS : q ∉ ([6619, 6659, 6689, 6691, 6719, 6733, 6737] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 6588 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [6619, 6659, 6689, 6691, 6719, 6733, 6737].elem k || [6599, 6607, 6637, 6653, 6661, 6673, 6679, 6701, 6703, 6709].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 13198) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13198 + 1: 3^2 | 527921+1.
      rw [show (2:ℕ) ^ 13198 = (2 ^ 200) ^ 65 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 65 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g527921 : 527921 ∈ P := S2 527921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 527921 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 527921 g527921 (by norm_num)
    · have hd := tpd (d := 13214) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13214 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 13214 = (2 ^ 200) ^ 66 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1823533 : 1823533 ∈ P := S2 1823533 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1823533 (by norm_num))
      have g14947 : 14947 ∈ P := S1 14947 (by norm_num) (by norm_num) (hnz (by norm_num)) 1823533 g1823533 (by norm_num)
      have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 14947 g14947 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 101 g101 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 13274) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13274 + 1: 19 | 3822913+1 and 19 | 37+1.
      rw [show (2:ℕ) ^ 13274 = (2 ^ 200) ^ 66 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3822913 : 3822913 ∈ P := S2 3822913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3822913 (by norm_num))
      have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 3822913 g3822913 (by norm_num)
      exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 3822913 g3822913 37 g37 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13306) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13306 + 1: 17^2 | 638689+1.
      rw [show (2:ℕ) ^ 13306 = (2 ^ 200) ^ 66 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g638689 : 638689 ∈ P := S2 638689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 638689 (by norm_num))
      exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 638689 g638689 (by norm_num)
    · have hd := tpd (d := 13322) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13322 + 1: 37 | 479593+1 and 37 | 1465421+1.
      rw [show (2:ℕ) ^ 13322 = (2 ^ 200) ^ 66 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g479593 : 479593 ∈ P := S2 479593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 479593 (by norm_num))
      have g1465421 : 1465421 ∈ P := S2 1465421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1465421 (by norm_num))
      exact absurd (S3 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 479593 g479593 1465421 g1465421 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13346) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13346 + 1: 3^2 | 26693+1.
      rw [show (2:ℕ) ^ 13346 = (2 ^ 200) ^ 66 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g26693 : 26693 ∈ P := S2 26693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26693 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26693 g26693 (by norm_num)
    · have hd := tpd (d := 13358) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13358 + 1: 3 | 26717+1 and 3 | 3553229+1.
      rw [show (2:ℕ) ^ 13358 = (2 ^ 200) ^ 66 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 66 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g26717 : 26717 ∈ P := S2 26717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26717 (by norm_num))
      have g3553229 : 3553229 ∈ P := S2 3553229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3553229 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26717 g26717 3553229 g3553229 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13402) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13402 + 1: 3 | 53609+1 and 3 | 375257+1.
      rw [show (2:ℕ) ^ 13402 = (2 ^ 200) ^ 67 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g53609 : 53609 ∈ P := S2 53609 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 53609 (by norm_num))
      have g375257 : 375257 ∈ P := S2 375257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 375257 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53609 g53609 375257 g375257 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13406) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13406 + 1: 3 | 26813+1 and 3 | 41+1.
      rw [show (2:ℕ) ^ 13406 = (2 ^ 200) ^ 67 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g26813 : 26813 ∈ P := S2 26813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26813 (by norm_num))
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 26813 g26813 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26813 g26813 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13418 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 13418 = (2 ^ 200) ^ 67 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g724573 : 724573 ∈ P := S2 724573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 724573 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 724573 g724573 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c30 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 6738 ≤ q) (h2 : q < 6888)
    (hS : q ∉ ([6779, 6781, 6791, 6871] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 6738 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [6779, 6781, 6791, 6871].elem k || [6761, 6763, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6883].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 13522) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13522 + 1: 3 | 11+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 13522 = (2 ^ 200) ^ 67 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g24582997 : 24582997 ∈ P := S2 24582997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24582997 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 24582997 g24582997 (by norm_num)
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 24582997 g24582997 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13526) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13526 + 1: 3^2 | 5139881+1.
      rw [show (2:ℕ) ^ 13526 = (2 ^ 200) ^ 67 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5139881 : 5139881 ∈ P := S2 5139881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5139881 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5139881 g5139881 (by norm_num)
    · have hd := tpd (d := 13586) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13586 + 1: 79 | 157+1 and 79 | 1086881+1.
      rw [show (2:ℕ) ^ 13586 = (2 ^ 200) ^ 67 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 67 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g1086881 : 1086881 ∈ P := S2 1086881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1086881 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 1086881 g1086881 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13606) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13606 + 1: 7 | 13061761+1 and 7 | 13+1.
      rw [show (2:ℕ) ^ 13606 = (2 ^ 200) ^ 68 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g13061761 : 13061761 ∈ P := S2 13061761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13061761 (by norm_num))
      have g932983 : 932983 ∈ P := S1 932983 (by norm_num) (by norm_num) (hnz (by norm_num)) 13061761 g13061761 (by norm_num)
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 932983 g932983 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13061761 g13061761 13 g13 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13646) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13646 + 1: 3^2 | 109169+1.
      rw [show (2:ℕ) ^ 13646 = (2 ^ 200) ^ 68 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g109169 : 109169 ∈ P := S2 109169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109169 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 109169 g109169 (by norm_num)
    · have hd := tpd (d := 13654) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13654 + 1: 3 | 54617+1 and 3 | 791933+1.
      rw [show (2:ℕ) ^ 13654 = (2 ^ 200) ^ 68 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g54617 : 54617 ∈ P := S2 54617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54617 (by norm_num))
      have g791933 : 791933 ∈ P := S2 791933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 791933 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54617 g54617 791933 g791933 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13658) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13658 + 1: 3 | 24447821+1 and 3 | 786701+1.
      rw [show (2:ℕ) ^ 13658 = (2 ^ 200) ^ 68 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g24447821 : 24447821 ∈ P := S2 24447821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24447821 (by norm_num))
      have g7867009 : 7867009 ∈ P := S2 7867009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7867009 (by norm_num))
      have g786701 : 786701 ∈ P := S1 786701 (by norm_num) (by norm_num) (hnz (by norm_num)) 7867009 g7867009 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 24447821 g24447821 786701 g786701 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13666) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13666 + 1: 3 | 1940573+1 and 3 | 167+1.
      rw [show (2:ℕ) ^ 13666 = (2 ^ 200) ^ 68 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1940573 : 1940573 ∈ P := S2 1940573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1940573 (by norm_num))
      have g163993 : 163993 ∈ P := S2 163993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 163993 (by norm_num))
      have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 163993 g163993 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1940573 g1940573 167 g167 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13682) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13682 + 1: 7 | 13+1 and 7 | 3947+1.
      rw [show (2:ℕ) ^ 13682 = (2 ^ 200) ^ 68 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g820921 : 820921 ∈ P := S2 820921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 820921 (by norm_num))
      have g410461 : 410461 ∈ P := S1 410461 (by norm_num) (by norm_num) (hnz (by norm_num)) 820921 g820921 (by norm_num)
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 410461 g410461 (by norm_num)
      have g15787 : 15787 ∈ P := S1 15787 (by norm_num) (by norm_num) (hnz (by norm_num)) 410461 g410461 (by norm_num)
      have g3947 : 3947 ∈ P := S1 3947 (by norm_num) (by norm_num) (hnz (by norm_num)) 15787 g15787 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3947 g3947 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13714) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13714 + 1: 3^2 | 18701+1.
      rw [show (2:ℕ) ^ 13714 = (2 ^ 200) ^ 68 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g411421 : 411421 ∈ P := S2 411421 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 411421 (by norm_num))
      have g18701 : 18701 ∈ P := S1 18701 (by norm_num) (by norm_num) (hnz (by norm_num)) 411421 g411421 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 18701 g18701 (by norm_num)
    · have hd := tpd (d := 13726) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13726 + 1: 3^2 | 713753+1.
      rw [show (2:ℕ) ^ 13726 = (2 ^ 200) ^ 68 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g713753 : 713753 ∈ P := S2 713753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 713753 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 713753 g713753 (by norm_num)
    · have hd := tpd (d := 13738) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13738 + 1: 19^2 | 30251077+1.
      rw [show (2:ℕ) ^ 13738 = (2 ^ 200) ^ 68 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30251077 : 30251077 ∈ P := S2 30251077 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30251077 (by norm_num))
      exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 30251077 g30251077 (by norm_num)
    · have hd := tpd (d := 13766) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13766 + 1: 3^2 | 19767977+1.
      rw [show (2:ℕ) ^ 13766 = (2 ^ 200) ^ 68 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g19767977 : 19767977 ∈ P := S2 19767977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19767977 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 19767977 g19767977 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c31 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 6888 ≤ q) (h2 : q < 7038)
    (hS : q ∉ ([6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 6888 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019].elem k || [6899, 6911, 6917, 6947, 6977, 6983, 6991, 6997, 7001, 7027].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 13798) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13798 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 13798 = (2 ^ 200) ^ 68 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 68 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g634709 : 634709 ∈ P := S2 634709 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 634709 (by norm_num))
      have g21157 : 21157 ∈ P := S1 21157 (by norm_num) (by norm_num) (hnz (by norm_num)) 634709 g634709 (by norm_num)
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 21157 g21157 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 13822) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13822 + 1: 79 | 157+1 and 79 | 21120017+1.
      rw [show (2:ℕ) ^ 13822 = (2 ^ 200) ^ 69 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g21120017 : 21120017 ∈ P := S2 21120017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 21120017 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 21120017 g21120017 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 13834) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13834 + 1: 11^2 | 241+1.
      rw [show (2:ℕ) ^ 13834 = (2 ^ 200) ^ 69 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g747037 : 747037 ∈ P := S2 747037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 747037 (by norm_num))
      have g12049 : 12049 ∈ P := S1 12049 (by norm_num) (by norm_num) (hnz (by norm_num)) 747037 g747037 (by norm_num)
      have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 12049 g12049 (by norm_num)
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
    · have hd := tpd (d := 13894) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13894 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 13894 = (2 ^ 200) ^ 69 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3473501 : 3473501 ∈ P := S2 3473501 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3473501 (by norm_num))
      have g578917 : 578917 ∈ P := S1 578917 (by norm_num) (by norm_num) (hnz (by norm_num)) 3473501 g3473501 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 578917 g578917 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 13954) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13954 + 1: 3^2 | 55817+1.
      rw [show (2:ℕ) ^ 13954 = (2 ^ 200) ^ 69 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g55817 : 55817 ∈ P := S2 55817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55817 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 55817 g55817 (by norm_num)
    · have hd := tpd (d := 13966) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13966 + 1: 3^2 | 139661+1.
      rw [show (2:ℕ) ^ 13966 = (2 ^ 200) ^ 69 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g139661 : 139661 ∈ P := S2 139661 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139661 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 139661 g139661 (by norm_num)
    · have hd := tpd (d := 13982) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13982 + 1: 3^2 | 3527+1.
      rw [show (2:ℕ) ^ 13982 = (2 ^ 200) ^ 69 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g782993 : 782993 ∈ P := S2 782993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 782993 (by norm_num))
      have g3527 : 3527 ∈ P := S1 3527 (by norm_num) (by norm_num) (hnz (by norm_num)) 782993 g782993 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3527 g3527 (by norm_num)
    · have hd := tpd (d := 13994) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^13994 + 1: 3 | 11+1 and 3 | 137+1.
      rw [show (2:ℕ) ^ 13994 = (2 ^ 200) ^ 69 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 69 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g335857 : 335857 ∈ P := S2 335857 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 335857 (by norm_num))
      have g307 : 307 ∈ P := S1 307 (by norm_num) (by norm_num) (hnz (by norm_num)) 335857 g335857 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 307 g307 (by norm_num)
      have g547 : 547 ∈ P := S1 547 (by norm_num) (by norm_num) (hnz (by norm_num)) 335857 g335857 (by norm_num)
      have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 137 g137 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14002) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14002 + 1: 3 | 56009+1 and 3 | 560081+1.
      rw [show (2:ℕ) ^ 14002 = (2 ^ 200) ^ 70 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g56009 : 56009 ∈ P := S2 56009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56009 (by norm_num))
      have g560081 : 560081 ∈ P := S2 560081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 560081 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 56009 g56009 560081 g560081 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14054) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14054 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 14054 = (2 ^ 200) ^ 70 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28109 : 28109 ∈ P := S2 28109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28109 (by norm_num))
      have g937 : 937 ∈ P := S1 937 (by norm_num) (by norm_num) (hnz (by norm_num)) 28109 g28109 (by norm_num)
      have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 937 g937 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c32 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 7038 ≤ q) (h2 : q < 7188)
    (hS : q ∉ ([7039, 7103, 7151] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 7038 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [7039, 7103, 7151].elem k || [7043, 7057, 7069, 7079, 7109, 7121, 7127, 7129, 7159, 7177, 7187].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 14086) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14086 + 1: 3 | 394409+1 and 3 | 173+1.
      rw [show (2:ℕ) ^ 14086 = (2 ^ 200) ^ 70 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g394409 : 394409 ∈ P := S2 394409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 394409 (by norm_num))
      have g13147 : 13147 ∈ P := S1 13147 (by norm_num) (by norm_num) (hnz (by norm_num)) 394409 g394409 (by norm_num)
      have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 13147 g13147 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 394409 g394409 173 g173 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14114) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14114 + 1: 3^2 | 112913+1.
      rw [show (2:ℕ) ^ 14114 = (2 ^ 200) ^ 70 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g112913 : 112913 ∈ P := S2 112913 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 112913 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 112913 g112913 (by norm_num)
    · have hd := tpd (d := 14138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14138 + 1: 3^2 | 28277+1.
      rw [show (2:ℕ) ^ 14138 = (2 ^ 200) ^ 70 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28277 : 28277 ∈ P := S2 28277 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28277 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 28277 g28277 (by norm_num)
    · have hd := tpd (d := 14158) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14158 + 1: 3^2 | 481373+1.
      rw [show (2:ℕ) ^ 14158 = (2 ^ 200) ^ 70 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 70 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g481373 : 481373 ∈ P := S2 481373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 481373 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 481373 g481373 (by norm_num)
    · have hd := tpd (d := 14218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14218 + 1: 3 | 56873+1 and 3 | 9479+1.
      rw [show (2:ℕ) ^ 14218 = (2 ^ 200) ^ 71 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g56873 : 56873 ∈ P := S2 56873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 56873 (by norm_num))
      have g9479 : 9479 ∈ P := S1 9479 (by norm_num) (by norm_num) (hnz (by norm_num)) 56873 g56873 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 56873 g56873 9479 g9479 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14242 + 1: 3^2 | 107+1.
      rw [show (2:ℕ) ^ 14242 = (2 ^ 200) ^ 71 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17175853 : 17175853 ∈ P := S2 17175853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17175853 (by norm_num))
      have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 17175853 g17175853 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)
    · have hd := tpd (d := 14254) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14254 + 1: 7 | 5473537+1 and 7 | 41+1.
      rw [show (2:ℕ) ^ 14254 = (2 ^ 200) ^ 71 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5473537 : 5473537 ∈ P := S2 5473537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5473537 (by norm_num))
      have g390967 : 390967 ∈ P := S1 390967 (by norm_num) (by norm_num) (hnz (by norm_num)) 5473537 g5473537 (by norm_num)
      have g48871 : 48871 ∈ P := S1 48871 (by norm_num) (by norm_num) (hnz (by norm_num)) 390967 g390967 (by norm_num)
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 48871 g48871 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5473537 g5473537 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14258) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14258 + 1: 7^2 | 28517+1.
      rw [show (2:ℕ) ^ 14258 = (2 ^ 200) ^ 71 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g28517 : 28517 ∈ P := S2 28517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28517 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 28517 g28517 (by norm_num)
    · have hd := tpd (d := 14318) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14318 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 14318 = (2 ^ 200) ^ 71 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2061793 : 2061793 ∈ P := S2 2061793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2061793 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2061793 g2061793 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 14354) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14354 + 1: 3 | 114833+1 and 3 | 19139+1.
      rw [show (2:ℕ) ^ 14354 = (2 ^ 200) ^ 71 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g114833 : 114833 ∈ P := S2 114833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114833 (by norm_num))
      have g19139 : 19139 ∈ P := S1 19139 (by norm_num) (by norm_num) (hnz (by norm_num)) 114833 g114833 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 114833 g114833 19139 g19139 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14374 + 1: 3^2 | 7215749+1.
      rw [show (2:ℕ) ^ 14374 = (2 ^ 200) ^ 71 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7215749 : 7215749 ∈ P := S2 7215749 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7215749 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7215749 g7215749 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c33 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 7188 ≤ q) (h2 : q < 7338)
    (hS : q ∉ ([7211, 7219, 7229, 7243, 7253, 7309, 7321] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 7188 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [7211, 7219, 7229, 7243, 7253, 7309, 7321].elem k || [7193, 7207, 7213, 7237, 7247, 7283, 7297, 7307, 7331, 7333].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 14386) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14386 + 1: 3 | 11+1 and 3 | 59+1.
      rw [show (2:ℕ) ^ 14386 = (2 ^ 200) ^ 71 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 71 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g172633 : 172633 ∈ P := S2 172633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 172633 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 172633 g172633 (by norm_num)
      have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 172633 g172633 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 59 g59 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14414) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14414 + 1: 3 | 11+1 and 3 | 29+1.
      rw [show (2:ℕ) ^ 14414 = (2 ^ 200) ^ 72 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1210777 : 1210777 ∈ P := S2 1210777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1210777 (by norm_num))
      have g8293 : 8293 ∈ P := S1 8293 (by norm_num) (by norm_num) (hnz (by norm_num)) 1210777 g1210777 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 8293 g8293 (by norm_num)
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 8293 g8293 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 29 g29 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14426) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14426 + 1: 3^2 | 548189+1.
      rw [show (2:ℕ) ^ 14426 = (2 ^ 200) ^ 72 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g548189 : 548189 ∈ P := S2 548189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 548189 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 548189 g548189 (by norm_num)
    · have hd := tpd (d := 14474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14474 + 1: 3^2 | 115793+1.
      rw [show (2:ℕ) ^ 14474 = (2 ^ 200) ^ 72 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g115793 : 115793 ∈ P := S2 115793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 115793 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 115793 g115793 (by norm_num)
    · have hd := tpd (d := 14494) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14494 + 1: 3^2 | 57977+1.
      rw [show (2:ℕ) ^ 14494 = (2 ^ 200) ^ 72 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g57977 : 57977 ∈ P := S2 57977 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 57977 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 57977 g57977 (by norm_num)
    · have hd := tpd (d := 14566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14566 + 1: 3^2 | 1893581+1.
      rw [show (2:ℕ) ^ 14566 = (2 ^ 200) ^ 72 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1893581 : 1893581 ∈ P := S2 1893581 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1893581 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1893581 g1893581 (by norm_num)
    · have hd := tpd (d := 14594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14594 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 14594 = (2 ^ 200) ^ 72 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 72 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g554573 : 554573 ∈ P := S2 554573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 554573 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 554573 g554573 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 14614) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14614 + 1: 157 | 313+1 and 157 | 350737+1.
      rw [show (2:ℕ) ^ 14614 = (2 ^ 200) ^ 73 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g350737 : 350737 ∈ P := S2 350737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 350737 (by norm_num))
      exact absurd (S3 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 350737 g350737 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14662) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14662 + 1: 3 | 2785781+1 and 3 | 101+1.
      rw [show (2:ℕ) ^ 14662 = (2 ^ 200) ^ 73 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2785781 : 2785781 ∈ P := S2 2785781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2785781 (by norm_num))
      have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 2785781 g2785781 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2785781 g2785781 101 g101 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14666) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14666 + 1: 3 | 29333+1 and 3 | 4889+1.
      rw [show (2:ℕ) ^ 14666 = (2 ^ 200) ^ 73 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g29333 : 29333 ∈ P := S2 29333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29333 (by norm_num))
      have g4889 : 4889 ∈ P := S1 4889 (by norm_num) (by norm_num) (hnz (by norm_num)) 29333 g29333 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29333 g29333 4889 g4889 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c34 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 7338 ≤ q) (h2 : q < 7488)
    (hS : q ∉ ([7349, 7433] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 7338 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [7349, 7433].elem k || [7351, 7369, 7393, 7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 14702) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14702 + 1: 3 | 11+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 14702 = (2 ^ 200) ^ 73 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g264637 : 264637 ∈ P := S2 264637 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 264637 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 264637 g264637 (by norm_num)
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 264637 g264637 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14738) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14738 + 1: 3^2 | 1798037+1.
      rw [show (2:ℕ) ^ 14738 = (2 ^ 200) ^ 73 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1798037 : 1798037 ∈ P := S2 1798037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1798037 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1798037 g1798037 (by norm_num)
    · have hd := tpd (d := 14786) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14786 + 1: 3^2 | 29573+1.
      rw [show (2:ℕ) ^ 14786 = (2 ^ 200) ^ 73 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 73 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g29573 : 29573 ∈ P := S2 29573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29573 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29573 g29573 (by norm_num)
    · have hd := tpd (d := 14822) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14822 + 1: 3 | 2875469+1 and 3 | 101+1.
      rw [show (2:ℕ) ^ 14822 = (2 ^ 200) ^ 74 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2875469 : 2875469 ∈ P := S2 2875469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2875469 (by norm_num))
      have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 2875469 g2875469 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2875469 g2875469 101 g101 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14834) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14834 + 1: 3 | 29669+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 14834 = (2 ^ 200) ^ 74 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g29669 : 29669 ∈ P := S2 29669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29669 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 29669 g29669 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29669 g29669 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14902 + 1: 3^2 | 685493+1.
      rw [show (2:ℕ) ^ 14902 = (2 ^ 200) ^ 74 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g685493 : 685493 ∈ P := S2 685493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 685493 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 685493 g685493 (by norm_num)
    · have hd := tpd (d := 14914) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14914 + 1: 3 | 954497+1 and 3 | 22699109+1.
      rw [show (2:ℕ) ^ 14914 = (2 ^ 200) ^ 74 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g954497 : 954497 ∈ P := S2 954497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 954497 (by norm_num))
      have g22699109 : 22699109 ∈ P := S2 22699109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22699109 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 954497 g954497 22699109 g22699109 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14918) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14918 + 1: 3 | 29837+1 and 3 | 8712113+1.
      rw [show (2:ℕ) ^ 14918 = (2 ^ 200) ^ 74 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g29837 : 29837 ∈ P := S2 29837 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29837 (by norm_num))
      have g8712113 : 8712113 ∈ P := S2 8712113 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8712113 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29837 g29837 8712113 g8712113 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14954) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14954 + 1: 3^2 | 3170249+1.
      rw [show (2:ℕ) ^ 14954 = (2 ^ 200) ^ 74 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g3170249 : 3170249 ∈ P := S2 3170249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3170249 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3170249 g3170249 (by norm_num)
    · have hd := tpd (d := 14962) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14962 + 1: 3 | 1316657+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 14962 = (2 ^ 200) ^ 74 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1316657 : 1316657 ∈ P := S2 1316657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1316657 (by norm_num))
      have g807949 : 807949 ∈ P := S2 807949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 807949 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 807949 g807949 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1316657 g1316657 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 14974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^14974 + 1: 7^2 | 808597+1.
      rw [show (2:ℕ) ^ 14974 = (2 ^ 200) ^ 74 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 74 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g808597 : 808597 ∈ P := S2 808597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 808597 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 808597 g808597 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c35 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 7488 ≤ q) (h2 : q < 7638)
    (hS : q ∉ ([7489, 7499, 7517, 7529, 7561, 7591, 7607] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 7488 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [7489, 7499, 7517, 7529, 7561, 7591, 7607].elem k || [7507, 7523, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7583, 7589, 7603, 7621].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 15014) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15014 + 1: 3 | 30029+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 15014 = (2 ^ 200) ^ 75 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30029 : 30029 ∈ P := S2 30029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30029 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 30029 g30029 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30029 g30029 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15046) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15046 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 15046 = (2 ^ 200) ^ 75 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g993037 : 993037 ∈ P := S2 993037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 993037 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 993037 g993037 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 15074) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15074 + 1: 3^2 | 200987+1.
      rw [show (2:ℕ) ^ 15074 = (2 ^ 200) ^ 75 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1205921 : 1205921 ∈ P := S2 1205921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1205921 (by norm_num))
      have g200987 : 200987 ∈ P := S1 200987 (by norm_num) (by norm_num) (hnz (by norm_num)) 1205921 g1205921 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 200987 g200987 (by norm_num)
    · have hd := tpd (d := 15082) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15082 + 1: 3^2 | 23769233+1.
      rw [show (2:ℕ) ^ 15082 = (2 ^ 200) ^ 75 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g23769233 : 23769233 ∈ P := S2 23769233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23769233 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23769233 g23769233 (by norm_num)
    · have hd := tpd (d := 15094) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15094 + 1: 7^2 | 724513+1.
      rw [show (2:ℕ) ^ 15094 = (2 ^ 200) ^ 75 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g724513 : 724513 ∈ P := S2 724513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 724513 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 724513 g724513 (by norm_num)
    · have hd := tpd (d := 15098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15098 + 1: 3 | 30197+1 and 3 | 25666601+1.
      rw [show (2:ℕ) ^ 15098 = (2 ^ 200) ^ 75 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30197 : 30197 ∈ P := S2 30197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30197 (by norm_num))
      have g25666601 : 25666601 ∈ P := S2 25666601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25666601 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30197 g30197 25666601 g25666601 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15118) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15118 + 1: 11^2 | 241+1.
      rw [show (2:ℕ) ^ 15118 = (2 ^ 200) ^ 75 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9977881 : 9977881 ∈ P := S2 9977881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9977881 (by norm_num))
      have g241 : 241 ∈ P := S1 241 (by norm_num) (by norm_num) (hnz (by norm_num)) 9977881 g9977881 (by norm_num)
      exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 241 g241 (by norm_num)
    · have hd := tpd (d := 15146) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15146 + 1: 3^2 | 30293+1.
      rw [show (2:ℕ) ^ 15146 = (2 ^ 200) ^ 75 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30293 : 30293 ∈ P := S2 30293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30293 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30293 g30293 (by norm_num)
    · have hd := tpd (d := 15154) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15154 + 1: 3^2 | 424313+1.
      rw [show (2:ℕ) ^ 15154 = (2 ^ 200) ^ 75 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g424313 : 424313 ∈ P := S2 424313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 424313 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 424313 g424313 (by norm_num)
    · have hd := tpd (d := 15166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15166 + 1: 3 | 173+1 and 3 | 263+1.
      rw [show (2:ℕ) ^ 15166 = (2 ^ 200) ^ 75 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g90997 : 90997 ∈ P := S2 90997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 90997 (by norm_num))
      have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 90997 g90997 (by norm_num)
      have g263 : 263 ∈ P := S1 263 (by norm_num) (by norm_num) (hnz (by norm_num)) 90997 g90997 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 263 g263 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15178) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15178 + 1: 7 | 516053+1 and 7 | 7740781+1.
      rw [show (2:ℕ) ^ 15178 = (2 ^ 200) ^ 75 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 75 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g516053 : 516053 ∈ P := S2 516053 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 516053 (by norm_num))
      have g7740781 : 7740781 ∈ P := S2 7740781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7740781 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 516053 g516053 7740781 g7740781 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15206) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15206 + 1: 7^2 | 91237+1.
      rw [show (2:ℕ) ^ 15206 = (2 ^ 200) ^ 76 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g91237 : 91237 ∈ P := S2 91237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91237 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 91237 g91237 (by norm_num)
    · have hd := tpd (d := 15242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15242 + 1: 3^2 | 4157+1.
      rw [show (2:ℕ) ^ 15242 = (2 ^ 200) ^ 76 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g91453 : 91453 ∈ P := S2 91453 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 91453 (by norm_num))
      have g4157 : 4157 ∈ P := S1 4157 (by norm_num) (by norm_num) (hnz (by norm_num)) 91453 g91453 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4157 g4157 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c36 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 7638 ≤ q) (h2 : q < 7788)
    (hS : q ∉ ([7691, 7699, 7757, 7759] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 7638 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [7691, 7699, 7757, 7759].elem k || [7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 15278) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15278 + 1: 3 | 30557+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 15278 = (2 ^ 200) ^ 76 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30557 : 30557 ∈ P := S2 30557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30557 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 30557 g30557 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30557 g30557 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15286) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15286 + 1: 3^2 | 611441+1.
      rw [show (2:ℕ) ^ 15286 = (2 ^ 200) ^ 76 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g611441 : 611441 ∈ P := S2 611441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 611441 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 611441 g611441 (by norm_num)
    · have hd := tpd (d := 15298) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15298 + 1: 19 | 183577+1 and 19 | 151+1.
      rw [show (2:ℕ) ^ 15298 = (2 ^ 200) ^ 76 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g183577 : 183577 ∈ P := S2 183577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 183577 (by norm_num))
      have g4831 : 4831 ∈ P := S1 4831 (by norm_num) (by norm_num) (hnz (by norm_num)) 183577 g183577 (by norm_num)
      have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 4831 g4831 (by norm_num)
      exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 183577 g183577 151 g151 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15338) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15338 + 1: 3 | 30677+1 and 3 | 173+1.
      rw [show (2:ℕ) ^ 15338 = (2 ^ 200) ^ 76 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30677 : 30677 ∈ P := S2 30677 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30677 (by norm_num))
      have g184057 : 184057 ∈ P := S2 184057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 184057 (by norm_num))
      have g13147 : 13147 ∈ P := S1 13147 (by norm_num) (by norm_num) (hnz (by norm_num)) 184057 g184057 (by norm_num)
      have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 13147 g13147 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30677 g30677 173 g173 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15346) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15346 + 1: 3 | 23+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 15346 = (2 ^ 200) ^ 76 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g276229 : 276229 ∈ P := S2 276229 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 276229 (by norm_num))
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 276229 g276229 (by norm_num)
      have g1201 : 1201 ∈ P := S1 1201 (by norm_num) (by norm_num) (hnz (by norm_num)) 276229 g276229 (by norm_num)
      have g601 : 601 ∈ P := S1 601 (by norm_num) (by norm_num) (hnz (by norm_num)) 1201 g1201 (by norm_num)
      have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 601 g601 (by norm_num)
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15362) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15362 + 1: 3^2 | 179+1.
      rw [show (2:ℕ) ^ 15362 = (2 ^ 200) ^ 76 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g17359061 : 17359061 ∈ P := S2 17359061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17359061 (by norm_num))
      have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 17359061 g17359061 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 (by norm_num)
    · have hd := tpd (d := 15374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15374 + 1: 3^2 | 971+1.
      rw [show (2:ℕ) ^ 15374 = (2 ^ 200) ^ 76 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 76 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g184489 : 184489 ∈ P := S2 184489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 184489 (by norm_num))
      have g971 : 971 ∈ P := S1 971 (by norm_num) (by norm_num) (hnz (by norm_num)) 184489 g184489 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 971 g971 (by norm_num)
    · have hd := tpd (d := 15406) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15406 + 1: 3^2 | 154061+1.
      rw [show (2:ℕ) ^ 15406 = (2 ^ 200) ^ 77 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g154061 : 154061 ∈ P := S2 154061 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 154061 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 154061 g154061 (by norm_num)
    · have hd := tpd (d := 15434) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15434 + 1: 3^2 | 30869+1.
      rw [show (2:ℕ) ^ 15434 = (2 ^ 200) ^ 77 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30869 : 30869 ∈ P := S2 30869 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30869 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30869 g30869 (by norm_num)
    · have hd := tpd (d := 15446) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15446 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 15446 = (2 ^ 200) ^ 77 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30893 : 30893 ∈ P := S2 30893 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30893 (by norm_num))
      have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 30893 g30893 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 271 g271 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 15454) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15454 + 1: 3^2 | 6088877+1.
      rw [show (2:ℕ) ^ 15454 = (2 ^ 200) ^ 77 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g6088877 : 6088877 ∈ P := S2 6088877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6088877 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6088877 g6088877 (by norm_num)
    · have hd := tpd (d := 15482) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15482 + 1: 7 | 30468577+1 and 7 | 2176327+1.
      rw [show (2:ℕ) ^ 15482 = (2 ^ 200) ^ 77 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g30468577 : 30468577 ∈ P := S2 30468577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30468577 (by norm_num))
      have g2176327 : 2176327 ∈ P := S1 2176327 (by norm_num) (by norm_num) (hnz (by norm_num)) 30468577 g30468577 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 30468577 g30468577 2176327 g2176327 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15506 + 1: 3^2 | 31013+1.
      rw [show (2:ℕ) ^ 15506 = (2 ^ 200) ^ 77 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31013 : 31013 ∈ P := S2 31013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31013 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 31013 g31013 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c37 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 7788 ≤ q) (h2 : q < 7938)
    (hS : q ∉ ([7817, 7823, 7841, 7873, 7877, 7901] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 7788 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [7817, 7823, 7841, 7873, 7877, 7901].elem k || [7789, 7793, 7829, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 15578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15578 + 1: 3 | 5826173+1 and 3 | 97103+1.
      rw [show (2:ℕ) ^ 15578 = (2 ^ 200) ^ 77 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5826173 : 5826173 ∈ P := S2 5826173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5826173 (by norm_num))
      have g971029 : 971029 ∈ P := S1 971029 (by norm_num) (by norm_num) (hnz (by norm_num)) 5826173 g5826173 (by norm_num)
      have g97103 : 97103 ∈ P := S1 97103 (by norm_num) (by norm_num) (hnz (by norm_num)) 971029 g971029 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5826173 g5826173 97103 g97103 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15586) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15586 + 1: 3^2 | 155861+1.
      rw [show (2:ℕ) ^ 15586 = (2 ^ 200) ^ 77 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 77 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g155861 : 155861 ∈ P := S2 155861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 155861 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 155861 g155861 (by norm_num)
    · have hd := tpd (d := 15658) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15658 + 1: 3 | 62633+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 15658 = (2 ^ 200) ^ 78 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g62633 : 62633 ∈ P := S2 62633 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 62633 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 62633 g62633 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 62633 g62633 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15706) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15706 + 1: 13^2 | 5407+1.
      rw [show (2:ℕ) ^ 15706 = (2 ^ 200) ^ 78 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g659653 : 659653 ∈ P := S2 659653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 659653 (by norm_num))
      have g5407 : 5407 ∈ P := S1 5407 (by norm_num) (by norm_num) (hnz (by norm_num)) 659653 g659653 (by norm_num)
      exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 5407 g5407 (by norm_num)
    · have hd := tpd (d := 15734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15734 + 1: 3 | 31469+1 and 3 | 13248029+1.
      rw [show (2:ℕ) ^ 15734 = (2 ^ 200) ^ 78 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31469 : 31469 ∈ P := S2 31469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31469 (by norm_num))
      have g13248029 : 13248029 ∈ P := S2 13248029 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13248029 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 31469 g31469 13248029 g13248029 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15758) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15758 + 1: 3^2 | 31517+1.
      rw [show (2:ℕ) ^ 15758 = (2 ^ 200) ^ 78 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31517 : 31517 ∈ P := S2 31517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31517 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 31517 g31517 (by norm_num)
    · have hd := tpd (d := 15766) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15766 + 1: 3^2 | 233+1.
      rw [show (2:ℕ) ^ 15766 = (2 ^ 200) ^ 78 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 78 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g94597 : 94597 ∈ P := S2 94597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 94597 (by norm_num))
      have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 94597 g94597 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 (by norm_num)
    · have hd := tpd (d := 15814) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15814 + 1: 3 | 11+1 and 3 | 383+1.
      rw [show (2:ℕ) ^ 15814 = (2 ^ 200) ^ 79 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2182333 : 2182333 ∈ P := S2 2182333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2182333 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2182333 g2182333 (by norm_num)
      have g383 : 383 ∈ P := S1 383 (by norm_num) (by norm_num) (hnz (by norm_num)) 2182333 g2182333 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 383 g383 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15838) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15838 + 1: 3 | 348437+1 and 3 | 58073+1.
      rw [show (2:ℕ) ^ 15838 = (2 ^ 200) ^ 79 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g348437 : 348437 ∈ P := S2 348437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 348437 (by norm_num))
      have g58073 : 58073 ∈ P := S1 58073 (by norm_num) (by norm_num) (hnz (by norm_num)) 348437 g348437 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 348437 g348437 58073 g58073 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15854) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15854 + 1: 3 | 227+1 and 3 | 3083+1.
      rw [show (2:ℕ) ^ 15854 = (2 ^ 200) ^ 79 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g9797773 : 9797773 ∈ P := S2 9797773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9797773 (by norm_num))
      have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 9797773 g9797773 (by norm_num)
      have g3083 : 3083 ∈ P := S1 3083 (by norm_num) (by norm_num) (hnz (by norm_num)) 9797773 g9797773 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 3083 g3083 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15866) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15866 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 15866 = (2 ^ 200) ^ 79 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1364477 : 1364477 ∈ P := S2 1364477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1364477 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 1364477 g1364477 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 15874) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15874 + 1: 3^2 | 1301669+1.
      rw [show (2:ℕ) ^ 15874 = (2 ^ 200) ^ 79 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g1301669 : 1301669 ∈ P := S2 1301669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1301669 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1301669 g1301669 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c38 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 7938 ≤ q) (h2 : q < 8088)
    (hS : q ∉ ([7949, 7963, 8087] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 7938 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [7949, 7963, 8087].elem k || [7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 15902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15902 + 1: 3 | 127217+1 and 3 | 2703341+1.
      rw [show (2:ℕ) ^ 15902 = (2 ^ 200) ^ 79 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g127217 : 127217 ∈ P := S2 127217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 127217 (by norm_num))
      have g2703341 : 2703341 ∈ P := S2 2703341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2703341 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 127217 g127217 2703341 g2703341 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 15986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^15986 + 1: 73^2 | 31973+1.
      rw [show (2:ℕ) ^ 15986 = (2 ^ 200) ^ 79 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 79 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g31973 : 31973 ∈ P := S2 31973 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31973 (by norm_num))
      exact S6 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 31973 g31973 (by norm_num)
    · have hd := tpd (d := 16018) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16018 + 1: 3 | 544613+1 and 3 | 1986233+1.
      rw [show (2:ℕ) ^ 16018 = (2 ^ 200) ^ 80 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g544613 : 544613 ∈ P := S2 544613 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 544613 (by norm_num))
      have g1986233 : 1986233 ∈ P := S2 1986233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1986233 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 544613 g544613 1986233 g1986233 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16022 + 1: 3 | 2050817+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 16022 = (2 ^ 200) ^ 80 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2050817 : 2050817 ∈ P := S2 2050817 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2050817 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2050817 g2050817 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2050817 g2050817 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16034) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16034 + 1: 3 | 32069+1 and 3 | 29+1.
      rw [show (2:ℕ) ^ 16034 = (2 ^ 200) ^ 80 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32069 : 32069 ∈ P := S2 32069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32069 (by norm_num))
      have g1250653 : 1250653 ∈ P := S2 1250653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1250653 (by norm_num))
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1250653 g1250653 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32069 g32069 29 g29 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16078 + 1: 11 | 96469+1 and 11 | 439+1.
      rw [show (2:ℕ) ^ 16078 = (2 ^ 200) ^ 80 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g96469 : 96469 ∈ P := S2 96469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96469 (by norm_num))
      have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 96469 g96469 (by norm_num)
      have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
      exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 96469 g96469 439 g439 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16106) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16106 + 1: 7 | 32213+1 and 7 | 13+1.
      rw [show (2:ℕ) ^ 16106 = (2 ^ 200) ^ 80 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32213 : 32213 ∈ P := S2 32213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32213 (by norm_num))
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 32213 g32213 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 32213 g32213 13 g13 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16118) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16118 + 1: 3^2 | 32237+1.
      rw [show (2:ℕ) ^ 16118 = (2 ^ 200) ^ 80 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32237 : 32237 ∈ P := S2 32237 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32237 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32237 g32237 (by norm_num)
    · have hd := tpd (d := 16138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16138 + 1: 3 | 64553+1 and 3 | 4518641+1.
      rw [show (2:ℕ) ^ 16138 = (2 ^ 200) ^ 80 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g64553 : 64553 ∈ P := S2 64553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64553 (by norm_num))
      have g4518641 : 4518641 ∈ P := S2 4518641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4518641 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 64553 g64553 4518641 g4518641 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16162) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16162 + 1: 3 | 40695917+1 and 3 | 101+1.
      rw [show (2:ℕ) ^ 16162 = (2 ^ 200) ^ 80 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g40695917 : 40695917 ∈ P := S2 40695917 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 40695917 (by norm_num))
      have g65851 : 65851 ∈ P := S1 65851 (by norm_num) (by norm_num) (hnz (by norm_num)) 40695917 g40695917 (by norm_num)
      have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 65851 g65851 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 40695917 g40695917 101 g101 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c39 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 8088 ≤ q) (h2 : q < 8238)
    (hS : q ∉ ([8089, 8123, 8171, 8191, 8219, 8221, 8231] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 8088 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [8089, 8123, 8171, 8191, 8219, 8221, 8231].elem k || [8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 16186) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16186 + 1: 3 | 453209+1 and 3 | 15107+1.
      rw [show (2:ℕ) ^ 16186 = (2 ^ 200) ^ 80 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g453209 : 453209 ∈ P := S2 453209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 453209 (by norm_num))
      have g15107 : 15107 ∈ P := S1 15107 (by norm_num) (by norm_num) (hnz (by norm_num)) 453209 g453209 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 453209 g453209 15107 g15107 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16202 + 1: 3 | 22780013+1 and 3 | 83+1.
      rw [show (2:ℕ) ^ 16202 = (2 ^ 200) ^ 81 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g22780013 : 22780013 ∈ P := S2 22780013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 22780013 (by norm_num))
      have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 22780013 g22780013 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 22780013 g22780013 83 g83 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16222) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16222 + 1: 3 | 162221+1 and 3 | 551549+1.
      rw [show (2:ℕ) ^ 16222 = (2 ^ 200) ^ 81 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g162221 : 162221 ∈ P := S2 162221 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 162221 (by norm_num))
      have g551549 : 551549 ∈ P := S2 551549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 551549 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 162221 g162221 551549 g551549 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16234) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16234 + 1: 79 | 157+1 and 79 | 64937+1.
      rw [show (2:ℕ) ^ 16234 = (2 ^ 200) ^ 81 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g64937 : 64937 ∈ P := S2 64937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 64937 (by norm_num))
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 64937 g64937 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16294) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16294 + 1: 3 | 29+1 and 3 | 59+1.
      rw [show (2:ℕ) ^ 16294 = (2 ^ 200) ^ 81 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g684349 : 684349 ∈ P := S2 684349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 684349 (by norm_num))
      have g13687 : 13687 ∈ P := S1 13687 (by norm_num) (by norm_num) (hnz (by norm_num)) 684349 g684349 (by norm_num)
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 13687 g13687 (by norm_num)
      have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 13687 g13687 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 59 g59 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16322) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16322 + 1: 3 | 326441+1 and 3 | 41+1.
      rw [show (2:ℕ) ^ 16322 = (2 ^ 200) ^ 81 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g326441 : 326441 ∈ P := S2 326441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 326441 (by norm_num))
      have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 326441 g326441 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 326441 g326441 41 g41 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16334) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16334 + 1: 3^2 | 971+1.
      rw [show (2:ℕ) ^ 16334 = (2 ^ 200) ^ 81 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g5684233 : 5684233 ∈ P := S2 5684233 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5684233 (by norm_num))
      have g971 : 971 ∈ P := S1 971 (by norm_num) (by norm_num) (hnz (by norm_num)) 5684233 g5684233 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 971 g971 (by norm_num)
    · have hd := tpd (d := 16358) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16358 + 1: 3^2 | 10828997+1.
      rw [show (2:ℕ) ^ 16358 = (2 ^ 200) ^ 81 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g10828997 : 10828997 ∈ P := S2 10828997 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10828997 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10828997 g10828997 (by norm_num)
    · have hd := tpd (d := 16418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16418 + 1: 7^2 | 525377+1.
      rw [show (2:ℕ) ^ 16418 = (2 ^ 200) ^ 82 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g525377 : 525377 ∈ P := S2 525377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 525377 (by norm_num))
      exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 525377 g525377 (by norm_num)
    · have hd := tpd (d := 16466) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16466 + 1: 3 | 32933+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 16466 = (2 ^ 200) ^ 82 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g32933 : 32933 ∈ P := S2 32933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32933 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 32933 g32933 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32933 g32933 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16474 + 1: 3^2 | 53+1.
      rw [show (2:ℕ) ^ 16474 = (2 ^ 200) ^ 82 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g197689 : 197689 ∈ P := S2 197689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 197689 (by norm_num))
      have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 197689 g197689 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c40 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 8238 ≤ q) (h2 : q < 8388)
    (hS : q ∉ ([8291, 8363, 8377] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 8238 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [8291, 8363, 8377].elem k || [8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 16486) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16486 + 1: 3 | 14804429+1 and 3 | 493481+1.
      rw [show (2:ℕ) ^ 16486 = (2 ^ 200) ^ 82 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g14804429 : 14804429 ∈ P := S2 14804429 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14804429 (by norm_num))
      have g493481 : 493481 ∈ P := S1 493481 (by norm_num) (by norm_num) (hnz (by norm_num)) 14804429 g14804429 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14804429 g14804429 493481 g493481 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16526) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16526 + 1: 3^2 | 429677+1.
      rw [show (2:ℕ) ^ 16526 = (2 ^ 200) ^ 82 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g429677 : 429677 ∈ P := S2 429677 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 429677 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 429677 g429677 (by norm_num)
    · have hd := tpd (d := 16538) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16538 + 1: 7 | 11941+1 and 7 | 853+1.
      rw [show (2:ℕ) ^ 16538 = (2 ^ 200) ^ 82 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g7045189 : 7045189 ∈ P := S2 7045189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7045189 (by norm_num))
      have g11941 : 11941 ∈ P := S1 11941 (by norm_num) (by norm_num) (hnz (by norm_num)) 7045189 g7045189 (by norm_num)
      have g853 : 853 ∈ P := S1 853 (by norm_num) (by norm_num) (hnz (by norm_num)) 11941 g11941 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 11941 g11941 853 g853 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16546) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16546 + 1: 3 | 860393+1 and 3 | 743+1.
      rw [show (2:ℕ) ^ 16546 = (2 ^ 200) ^ 82 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g860393 : 860393 ∈ P := S2 860393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 860393 (by norm_num))
      have g743 : 743 ∈ P := S1 743 (by norm_num) (by norm_num) (hnz (by norm_num)) 860393 g860393 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 860393 g860393 743 g743 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16574) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16574 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 16574 = (2 ^ 200) ^ 82 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g33149 : 33149 ∈ P := S2 33149 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33149 (by norm_num))
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 33149 g33149 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 16586) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16586 + 1: 79 | 157+1 and 79 | 4423+1.
      rw [show (2:ℕ) ^ 16586 = (2 ^ 200) ^ 82 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
      have g132689 : 132689 ∈ P := S2 132689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132689 (by norm_num))
      have g4423 : 4423 ∈ P := S1 4423 (by norm_num) (by norm_num) (hnz (by norm_num)) 132689 g132689 (by norm_num)
      exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 4423 g4423 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16594 + 1: 3^2 | 165941+1.
      rw [show (2:ℕ) ^ 16594 = (2 ^ 200) ^ 82 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g165941 : 165941 ∈ P := S2 165941 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 165941 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 165941 g165941 (by norm_num)
    · have hd := tpd (d := 16622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16622 + 1: 3^2 | 2127617+1.
      rw [show (2:ℕ) ^ 16622 = (2 ^ 200) ^ 83 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2127617 : 2127617 ∈ P := S2 2127617 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2127617 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2127617 g2127617 (by norm_num)
    · have hd := tpd (d := 16634) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16634 + 1: 3^2 | 4229+1.
      rw [show (2:ℕ) ^ 16634 = (2 ^ 200) ^ 83 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g499021 : 499021 ∈ P := S2 499021 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 499021 (by norm_num))
      have g4229 : 4229 ∈ P := S1 4229 (by norm_num) (by norm_num) (hnz (by norm_num)) 499021 g499021 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4229 g4229 (by norm_num)
    · have hd := tpd (d := 16658) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16658 + 1: 3^2 | 33317+1.
      rw [show (2:ℕ) ^ 16658 = (2 ^ 200) ^ 83 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g33317 : 33317 ∈ P := S2 33317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33317 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33317 g33317 (by norm_num)
    · have hd := tpd (d := 16706) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16706 + 1: 3^2 | 557+1.
      rw [show (2:ℕ) ^ 16706 = (2 ^ 200) ^ 83 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g33413 : 33413 ∈ P := S2 33413 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33413 (by norm_num))
      have g5569 : 5569 ∈ P := S1 5569 (by norm_num) (by norm_num) (hnz (by norm_num)) 33413 g33413 (by norm_num)
      have g557 : 557 ∈ P := S1 557 (by norm_num) (by norm_num) (hnz (by norm_num)) 5569 g5569 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 557 g557 (by norm_num)
    · have hd := tpd (d := 16738) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16738 + 1: 3^2 | 167381+1.
      rw [show (2:ℕ) ^ 16738 = (2 ^ 200) ^ 83 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g167381 : 167381 ∈ P := S2 167381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167381 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 167381 g167381 (by norm_num)
    · have hd := tpd (d := 16774) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16774 + 1: 3 | 113+1 and 3 | 167+1.
      rw [show (2:ℕ) ^ 16774 = (2 ^ 200) ^ 83 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g301933 : 301933 ∈ P := S2 301933 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 301933 (by norm_num))
      have g150967 : 150967 ∈ P := S1 150967 (by norm_num) (by norm_num) (hnz (by norm_num)) 301933 g301933 (by norm_num)
      have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 150967 g150967 (by norm_num)
      have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 150967 g150967 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 167 g167 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c41 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 8388 ≤ q) (h2 : q < 8538)
    (hS : q ∉ ([8423, 8431, 8461, 8513, 8527] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 8388 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [8423, 8431, 8461, 8513, 8527].elem k || [8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 16778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16778 + 1: 100669 | 2^16778+1 and 100669 | 201337+1.
      rw [show (2:ℕ) ^ 16778 = (2 ^ 200) ^ 83 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g201337 : 201337 ∈ P := S2 201337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 201337 (by norm_num))
      exact S4 100669 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 100669 (by norm_num)) 201337 g201337 (by norm_num)
    · have hd := tpd (d := 16838) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16838 + 1: 3 | 4377881+1 and 3 | 23537+1.
      rw [show (2:ℕ) ^ 16838 = (2 ^ 200) ^ 84 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g4377881 : 4377881 ∈ P := S2 4377881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4377881 (by norm_num))
      have g23537 : 23537 ∈ P := S1 23537 (by norm_num) (by norm_num) (hnz (by norm_num)) 4377881 g4377881 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4377881 g4377881 23537 g23537 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16858) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16858 + 1: 3 | 674321+1 and 3 | 2596133+1.
      rw [show (2:ℕ) ^ 16858 = (2 ^ 200) ^ 84 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g674321 : 674321 ∈ P := S2 674321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 674321 (by norm_num))
      have g2596133 : 2596133 ∈ P := S2 2596133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2596133 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 674321 g674321 2596133 g2596133 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16886) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16886 + 1: 7 | 13+1 and 7 | 433+1.
      rw [show (2:ℕ) ^ 16886 = (2 ^ 200) ^ 84 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g33773 : 33773 ∈ P := S2 33773 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33773 (by norm_num))
      have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 33773 g33773 (by norm_num)
      have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 33773 g33773 (by norm_num)
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 433 g433 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16894) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16894 + 1: 7 | 67577+1 and 7 | 2432737+1.
      rw [show (2:ℕ) ^ 16894 = (2 ^ 200) ^ 84 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g67577 : 67577 ∈ P := S2 67577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67577 (by norm_num))
      have g2432737 : 2432737 ∈ P := S2 2432737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2432737 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 67577 g67577 2432737 g2432737 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 16934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^16934 + 1: 3^2 | 541889+1.
      rw [show (2:ℕ) ^ 16934 = (2 ^ 200) ^ 84 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g541889 : 541889 ∈ P := S2 541889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 541889 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 541889 g541889 (by norm_num)
    · have hd := tpd (d := 17002) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17002 + 1: 3 | 11+1 and 3 | 4637+1.
      rw [show (2:ℕ) ^ 17002 = (2 ^ 200) ^ 85 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g102013 : 102013 ∈ P := S2 102013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 102013 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 102013 g102013 (by norm_num)
      have g4637 : 4637 ∈ P := S1 4637 (by norm_num) (by norm_num) (hnz (by norm_num)) 102013 g102013 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 4637 g4637 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17042) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17042 + 1: 3^2 | 2385881+1.
      rw [show (2:ℕ) ^ 17042 = (2 ^ 200) ^ 85 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g2385881 : 2385881 ∈ P := S2 2385881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2385881 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2385881 g2385881 (by norm_num)
    · have hd := tpd (d := 17074) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17074 + 1: 3^2 | 1061+1.
      rw [show (2:ℕ) ^ 17074 = (2 ^ 200) ^ 85 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g8502853 : 8502853 ∈ P := S2 8502853 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8502853 (by norm_num))
      have g1061 : 1061 ∈ P := S1 1061 (by norm_num) (by norm_num) (hnz (by norm_num)) 8502853 g8502853 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1061 g1061 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c42 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 8538 ≤ q) (h2 : q < 8688)
    (hS : q ∉ ([8543, 8581, 8599, 8623, 8629, 8663, 8677] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 8538 150).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [8543, 8581, 8599, 8623, 8629, 8663, 8677].elem k || [8539, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 17078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17078 + 1: 3 | 34157+1 and 3 | 5693+1.
      rw [show (2:ℕ) ^ 17078 = (2 ^ 200) ^ 85 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g34157 : 34157 ∈ P := S2 34157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34157 (by norm_num))
      have g5693 : 5693 ∈ P := S1 5693 (by norm_num) (by norm_num) (hnz (by norm_num)) 34157 g34157 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34157 g34157 5693 g5693 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17126 + 1: 3^2 | 34253+1.
      rw [show (2:ℕ) ^ 17126 = (2 ^ 200) ^ 85 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g34253 : 34253 ∈ P := S2 34253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34253 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34253 g34253 (by norm_num)
    · have hd := tpd (d := 17146) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17146 + 1: 7 | 12550873+1 and 7 | 17591797+1.
      rw [show (2:ℕ) ^ 17146 = (2 ^ 200) ^ 85 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g12550873 : 12550873 ∈ P := S2 12550873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12550873 (by norm_num))
      have g17591797 : 17591797 ∈ P := S2 17591797 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17591797 (by norm_num))
      exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 12550873 g12550873 17591797 g17591797 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17194) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17194 + 1: 3^2 | 68777+1.
      rw [show (2:ℕ) ^ 17194 = (2 ^ 200) ^ 85 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g68777 : 68777 ∈ P := S2 68777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 68777 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 68777 g68777 (by norm_num)
    · have hd := tpd (d := 17218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17218 + 1: 3^2 | 4967+1.
      rw [show (2:ℕ) ^ 17218 = (2 ^ 200) ^ 86 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g516541 : 516541 ∈ P := S2 516541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 516541 (by norm_num))
      have g19867 : 19867 ∈ P := S1 19867 (by norm_num) (by norm_num) (hnz (by norm_num)) 516541 g516541 (by norm_num)
      have g4967 : 4967 ∈ P := S1 4967 (by norm_num) (by norm_num) (hnz (by norm_num)) 19867 g19867 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4967 g4967 (by norm_num)
    · have hd := tpd (d := 17254) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17254 + 1: 3 | 172541+1 and 3 | 149+1.
      rw [show (2:ℕ) ^ 17254 = (2 ^ 200) ^ 86 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g172541 : 172541 ∈ P := S2 172541 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 172541 (by norm_num))
      have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 172541 g172541 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 172541 g172541 149 g149 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17282) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17282 + 1: 3^2 | 449333+1.
      rw [show (2:ℕ) ^ 17282 = (2 ^ 200) ^ 86 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g449333 : 449333 ∈ P := S2 449333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 449333 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 449333 g449333 (by norm_num)
    · have hd := tpd (d := 17294) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17294 + 1: 3 | 34589+1 and 3 | 345881+1.
      rw [show (2:ℕ) ^ 17294 = (2 ^ 200) ^ 86 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g34589 : 34589 ∈ P := S2 34589 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34589 (by norm_num))
      have g345881 : 345881 ∈ P := S2 345881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 345881 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34589 g34589 345881 g345881 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17338) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17338 + 1: 3 | 797549+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 17338 = (2 ^ 200) ^ 86 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g797549 : 797549 ∈ P := S2 797549 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 797549 (by norm_num))
      have g13523641 : 13523641 ∈ P := S2 13523641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13523641 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13523641 g13523641 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 797549 g797549 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17362) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17362 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 17362 = (2 ^ 200) ^ 86 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g694481 : 694481 ∈ P := S2 694481 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 694481 (by norm_num))
      have g283 : 283 ∈ P := S1 283 (by norm_num) (by norm_num) (hnz (by norm_num)) 694481 g694481 (by norm_num)
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 283 g283 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)

set_option maxHeartbeats 40000000 in
theorem y54_c43 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (q : ℕ) (hq : q.Prime) (h1 : 8688 ≤ q) (h2 : q < 8850)
    (hS : q ∉ ([8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839] : List ℕ)) :
    ¬ q ∣ m := by
  have hb := List.all_eq_true.mp (show (List.range' 8688 162).all (fun k => (List.range' 2 94).any (fun f => k % f == 0) || [8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839].elem k || [8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849].elem k) = true by decide +kernel)
    q (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
  rcases hb with ((⟨f, hf, hfz⟩ | hb) | hb)
  · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
    have := List.mem_range'_1.mp hf
    rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
  · exact absurd hb hS
  · intro hd
    have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hd := tpd (d := 17378) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17378 + 1: 3^2 | 34757+1.
      rw [show (2:ℕ) ^ 17378 = (2 ^ 200) ^ 86 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g34757 : 34757 ∈ P := S2 34757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34757 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34757 g34757 (by norm_num)
    · have hd := tpd (d := 17386) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17386 + 1: 3^2 | 71+1.
      rw [show (2:ℕ) ^ 17386 = (2 ^ 200) ^ 86 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g278177 : 278177 ∈ P := S2 278177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 278177 (by norm_num))
      have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 278177 g278177 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)
    · have hd := tpd (d := 17398) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17398 + 1: 3 | 69593+1 and 3 | 3827561+1.
      rw [show (2:ℕ) ^ 17398 = (2 ^ 200) ^ 86 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 86 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g69593 : 69593 ∈ P := S2 69593 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69593 (by norm_num))
      have g3827561 : 3827561 ∈ P := S2 3827561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3827561 (by norm_num))
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 69593 g69593 3827561 g3827561 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17426) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17426 + 1: 3^2 | 139409+1.
      rw [show (2:ℕ) ^ 17426 = (2 ^ 200) ^ 87 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g139409 : 139409 ∈ P := S2 139409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139409 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 139409 g139409 (by norm_num)
    · have hd := tpd (d := 17438) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17438 + 1: 3^2 | 5813+1.
      rw [show (2:ℕ) ^ 17438 = (2 ^ 200) ^ 87 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g34877 : 34877 ∈ P := S2 34877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34877 (by norm_num))
      have g5813 : 5813 ∈ P := S1 5813 (by norm_num) (by norm_num) (hnz (by norm_num)) 34877 g34877 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5813 g5813 (by norm_num)
    · have hd := tpd (d := 17462) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17462 + 1: 3^2 | 139697+1.
      rw [show (2:ℕ) ^ 17462 = (2 ^ 200) ^ 87 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g139697 : 139697 ∈ P := S2 139697 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 139697 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 139697 g139697 (by norm_num)
    · have hd := tpd (d := 17474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17474 + 1: 3^2 | 233+1.
      rw [show (2:ℕ) ^ 17474 = (2 ^ 200) ^ 87 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g34949 : 34949 ∈ P := S2 34949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34949 (by norm_num))
      have g233 : 233 ∈ P := S1 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 34949 g34949 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 233 g233 (by norm_num)
    · have hd := tpd (d := 17482) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17482 + 1: 3^2 | 17+1.
      rw [show (2:ℕ) ^ 17482 = (2 ^ 200) ^ 87 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g174821 : 174821 ∈ P := S2 174821 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 174821 (by norm_num))
      have g29137 : 29137 ∈ P := S1 29137 (by norm_num) (by norm_num) (hnz (by norm_num)) 174821 g174821 (by norm_num)
      have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 29137 g29137 (by norm_num)
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)
    · have hd := tpd (d := 17506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17506 + 1: 3 | 29+1 and 3 | 1811+1.
      rw [show (2:ℕ) ^ 17506 = (2 ^ 200) ^ 87 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g105037 : 105037 ∈ P := S2 105037 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 105037 (by norm_num))
      have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 105037 g105037 (by norm_num)
      have g1811 : 1811 ∈ P := S1 1811 (by norm_num) (by norm_num) (hnz (by norm_num)) 105037 g105037 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 1811 g1811 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17558) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17558 + 1: 3^2 | 35117+1.
      rw [show (2:ℕ) ^ 17558 = (2 ^ 200) ^ 87 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g35117 : 35117 ∈ P := S2 35117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35117 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 35117 g35117 (by norm_num)
    · have hd := tpd (d := 17614) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17614 + 1: 3 | 70457+1 and 3 | 23+1.
      rw [show (2:ℕ) ^ 17614 = (2 ^ 200) ^ 88 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g70457 : 70457 ∈ P := S2 70457 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70457 (by norm_num))
      have g11743 : 11743 ∈ P := S1 11743 (by norm_num) (by norm_num) (hnz (by norm_num)) 70457 g70457 (by norm_num)
      have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 11743 g11743 (by norm_num)
      have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 367 g367 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 70457 g70457 23 g23 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17638) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17638 + 1: 3 | 15203957+1 and 3 | 11+1.
      rw [show (2:ℕ) ^ 17638 = (2 ^ 200) ^ 88 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g15203957 : 15203957 ∈ P := S2 15203957 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15203957 (by norm_num))
      have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 15203957 g15203957 (by norm_num)
      exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 15203957 g15203957 11 g11 (by norm_num) (by norm_num)) (by norm_num)
    · have hd := tpd (d := 17698) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h')
      -- 2^17698 + 1: 3^2 | 70793+1.
      rw [show (2:ℕ) ^ 17698 = (2 ^ 200) ^ 88 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
      have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
      have g70793 : 70793 ∈ P := S2 70793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 70793 (by norm_num))
      exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 70793 g70793 (by norm_num)

-- Section 2. The step.

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hS he h4 hbig hsv h15 h25 h27 hL h3 h5' hns hx => ?_⟩
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have hK : ∀ q, q.Prime → 7 ≤ q → q ≤ 8849 → q ∉ ([2267, 2287, 2357, 2381, 2411, 2473, 2477, 2521, 2543, 2557, 2579, 2591, 2621, 2657, 2659, 2693, 2699, 2719, 2749, 2789, 2797, 2837, 2843, 2897, 2963, 2971, 3011, 3019, 3041, 3083, 3181, 3217, 3251, 3257, 3271, 3323, 3361, 3373, 3389, 3433, 3511, 3533, 3557, 3571, 3613, 3617, 3671, 3673, 3677, 3727, 3733, 3761, 3797, 3823, 3863, 3917, 3919, 3929, 3947, 3989, 4019, 4021, 4093, 4099, 4129, 4153, 4177, 4211, 4229, 4241, 4243, 4339, 4357, 4373, 4421, 4451, 4463, 4517, 4547, 4561, 4597, 4651, 4657, 4663, 4733, 4789, 4793, 4813, 4861, 4871, 4903, 4909, 4957, 4967, 5021, 5023, 5077, 5081, 5099, 5101, 5147, 5227, 5231, 5261, 5279, 5303, 5323, 5333, 5381, 5393, 5399, 5413, 5419, 5437, 5471, 5479, 5519, 5623, 5641, 5647, 5689, 5741, 5801, 5813, 5827, 5867, 5903, 5939, 5981, 5987, 6011, 6067, 6163, 6173, 6199, 6211, 6217, 6221, 6263, 6269, 6287, 6299, 6301, 6311, 6323, 6353, 6373, 6397, 6421, 6469, 6529, 6551, 6553, 6563, 6569, 6581, 6619, 6659, 6689, 6691, 6719, 6733, 6737, 6779, 6781, 6791, 6871, 6907, 6949, 6959, 6961, 6967, 6971, 7013, 7019, 7039, 7103, 7151, 7211, 7219, 7229, 7243, 7253, 7309, 7321, 7349, 7433, 7489, 7499, 7517, 7529, 7561, 7591, 7607, 7691, 7699, 7757, 7759, 7817, 7823, 7841, 7873, 7877, 7901, 7949, 7963, 8087, 8089, 8123, 8171, 8191, 8219, 8221, 8231, 8291, 8363, 8377, 8423, 8431, 8461, 8513, 8527, 8543, 8581, 8599, 8623, 8629, 8663, 8677, 8707, 8747, 8761, 8783, 8803, 8821, 8831, 8837, 8839] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq h7 hX hs
    by_cases h420 : q ≤ 420
    · exact hsv q hq h7 h420
    by_cases hq2 : q ≤ 2237
    · have hb := List.all_eq_true.mp (show (List.range' 421 1817).all (fun k => (List.range' 2 47).any (fun f => k % f == 0) || [421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013].elem k || [601, 751, 811, 967, 991, 1009, 1019, 1031, 1033, 1039, 1049, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1283, 1289, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367, 1381, 1399, 1409, 1427, 1429, 1439, 1451, 1453, 1471, 1481, 1483, 1487, 1489, 1493, 1511, 1543, 1549, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1619, 1621, 1627, 1657, 1663, 1667, 1693, 1697, 1699, 1709, 1721, 1733, 1747, 1753, 1777, 1783, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1879, 1889, 1931, 1933, 1949, 1951, 1987, 1993, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2089, 2099, 2111, 2131, 2137, 2141, 2143, 2153, 2207, 2213, 2221, 2237].elem k || [653, 683, 821, 977, 983, 1021, 1061, 1153, 1193, 1213, 1277, 1279, 1291, 1321, 1373, 1423, 1433, 1447, 1459, 1499, 1523, 1531, 1553, 1559, 1613, 1637, 1669, 1723, 1741, 1759, 1787, 1801, 1871, 1877, 1901, 1907, 1913, 1973, 1979, 1997, 1999, 2003, 2053, 2087, 2113, 2129, 2161, 2179, 2203].elem k) = true by decide +kernel)
        q (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at hb
      rcases hb with (((⟨f, hf, hfz⟩ | h_hL) | h_hns) | h_hx)
      · have hfd : f ∣ q := Nat.dvd_of_mod_eq_zero hfz
        have := List.mem_range'_1.mp hf
        rcases hq.eq_one_or_self_of_dvd f hfd with rfl | rfl <;> omega
      · exact hL q (by simpa using h_hL)
      · exact hns q (by simpa using h_hns)
      · exact hx q (by simpa using h_hx)
    rcases (show (2238 ≤ q ∧ q < 2388) ∨ (2388 ≤ q ∧ q < 2538) ∨ (2538 ≤ q ∧ q < 2688) ∨ (2688 ≤ q ∧ q < 2838) ∨ (2838 ≤ q ∧ q < 2988) ∨ (2988 ≤ q ∧ q < 3138) ∨ (3138 ≤ q ∧ q < 3288) ∨ (3288 ≤ q ∧ q < 3438) ∨ (3438 ≤ q ∧ q < 3588) ∨ (3588 ≤ q ∧ q < 3738) ∨ (3738 ≤ q ∧ q < 3888) ∨ (3888 ≤ q ∧ q < 4038) ∨ (4038 ≤ q ∧ q < 4188) ∨ (4188 ≤ q ∧ q < 4338) ∨ (4338 ≤ q ∧ q < 4488) ∨ (4488 ≤ q ∧ q < 4638) ∨ (4638 ≤ q ∧ q < 4788) ∨ (4788 ≤ q ∧ q < 4938) ∨ (4938 ≤ q ∧ q < 5088) ∨ (5088 ≤ q ∧ q < 5238) ∨ (5238 ≤ q ∧ q < 5388) ∨ (5388 ≤ q ∧ q < 5538) ∨ (5538 ≤ q ∧ q < 5688) ∨ (5688 ≤ q ∧ q < 5838) ∨ (5838 ≤ q ∧ q < 5988) ∨ (5988 ≤ q ∧ q < 6138) ∨ (6138 ≤ q ∧ q < 6288) ∨ (6288 ≤ q ∧ q < 6438) ∨ (6438 ≤ q ∧ q < 6588) ∨ (6588 ≤ q ∧ q < 6738) ∨ (6738 ≤ q ∧ q < 6888) ∨ (6888 ≤ q ∧ q < 7038) ∨ (7038 ≤ q ∧ q < 7188) ∨ (7188 ≤ q ∧ q < 7338) ∨ (7338 ≤ q ∧ q < 7488) ∨ (7488 ≤ q ∧ q < 7638) ∨ (7638 ≤ q ∧ q < 7788) ∨ (7788 ≤ q ∧ q < 7938) ∨ (7938 ≤ q ∧ q < 8088) ∨ (8088 ≤ q ∧ q < 8238) ∨ (8238 ≤ q ∧ q < 8388) ∨ (8388 ≤ q ∧ q < 8538) ∨ (8538 ≤ q ∧ q < 8688) ∨ (8688 ≤ q ∧ q < 8850) by omega) with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exact y54_c0 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c1 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c2 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c3 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c4 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c5 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c6 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c7 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c8 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c9 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c10 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c11 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c12 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c13 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c14 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c15 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c16 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c17 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c18 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c19 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c20 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c21 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c22 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl <;> simp))
    · exact y54_c23 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c24 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c25 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl <;> simp))
    · exact y54_c26 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c27 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c28 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c29 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c30 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c31 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c32 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl <;> simp))
    · exact y54_c33 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c34 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl <;> simp))
    · exact y54_c35 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c36 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c37 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c38 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl <;> simp))
    · exact y54_c39 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c40 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl <;> simp))
    · exact y54_c41 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c42 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
    · exact y54_c43 hP E h4 q hq hc.1 hc.2 (fun h => hs (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  by_cases hx : ∃ q, q.Prime ∧ 7 ≤ q ∧ q ≤ 8849 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hS he h4 hbig h15 h25 h27 h3 h5' hK hx
    omega
  · have := h2 n h hS he h4 hbig h15 h25 h27 h3 h5' (fun q hq h7 hX hd => hx ⟨q, hq, h7, hX, hd⟩)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
