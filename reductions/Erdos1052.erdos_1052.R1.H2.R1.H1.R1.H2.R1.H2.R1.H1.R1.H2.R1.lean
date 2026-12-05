import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1 (5 is the only repeated odd prime,
-- 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, a >= 128, no prime 7..420 divides a, 15, 25, 27 do
-- not divide a, no prime of the parent's list 421..1013 divides a, and neither 3 nor 5 divides a) after
-- extending the prime sieve to 2237.  Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 5^4) prod_P (p + 1) = 2^(a+1) 5^4 prod_P p;
-- 1 + 5^4 = 2 * 313 forces the simple primes 313, 157, 79.  For a = 2 mod 4 and q odd, q | a makes a an odd
-- multiple of 2q, so 2^(2q) + 1 divides 2^a + 1 (mod_of_dvd_two_mod_four, tpd: shared lemmas of the parents).
--
-- PROVED BELOW (s54, lemmas k54_<q>), no hypothesis needed: no prime q of the following 124 divides a:
--   the parent's excepted primes 601, 751, 811, 967, 991, 1009, and 118 primes from 1019 to 2237
--   (every prime in 1014..2237 except the 44 listed in H1/H2).
--   Each chain starts at the primes p = 1 mod 4q of 2^(2q) + 1 below 4.3 * 10^7 (found by trial division,
--   re-checked by divisibility in Lean) and at 313, 157, 79; odd primes other than 5 of p + 1 for a simple p are
--   simple again; the chain ends in a prime with two sources (50), a square dividing some p+1 (74).
--   All primes used are below 4.3 * 10^7 (norm_num checks them).  The comment on each lemma names the contradiction.
-- The primes of the H1/H2 list (the parent's 653, 683, 821, 977, 983 and the unsieved primes up to 2237) have no
-- chain closing with these small primes.
--
-- H1 (OPEN): as the parent, with the new sieve, and one of the remaining primes up to 2237 divides a.
-- H2 (OPEN): as the parent, with the new sieve, and none of them does: every odd prime factor of a exceeds 2237.
-- Each keeps all parent conditions. No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

-- H1: the parent family with the new sieve, and a remaining prime up to 2237 divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ q ∈ ({601, 751, 811, 967, 991, 1009, 1019, 1031, 1033, 1039, 1049, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1283, 1289, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367, 1381, 1399, 1409, 1427, 1429, 1439, 1451, 1453, 1471, 1481, 1483, 1487, 1489, 1493, 1511, 1543, 1549, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1619, 1621, 1627, 1657, 1663, 1667, 1693, 1697, 1699, 1709, 1721, 1733, 1747, 1753, 1777, 1783, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1879, 1889, 1931, 1933, 1949, 1951, 1987, 1993, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2089, 2099, 2111, 2131, 2137, 2141, 2143, 2153, 2207, 2213, 2221, 2237} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ({653, 683, 821, 977, 983, 1021, 1061, 1153, 1193, 1213, 1277, 1279, 1291, 1321, 1373, 1423, 1433, 1447, 1459, 1499, 1523, 1531, 1553, 1559, 1613, 1637, 1669, 1723, 1741, 1759, 1787, 1801, 1871, 1877, 1901, 1907, 1913, 1973, 1979, 1997, 1999, 2003, 2053, 2087, 2113, 2129, 2161, 2179, 2203} : Finset ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the new sieve, and every odd prime factor of a exceeds 2237.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    (∀ q ∈ ({421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 691, 701, 709, 719, 727, 733, 739, 743, 757, 761, 769, 773, 787, 797, 809, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 971, 997, 1013} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ q ∈ ({601, 751, 811, 967, 991, 1009, 1019, 1031, 1033, 1039, 1049, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1283, 1289, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367, 1381, 1399, 1409, 1427, 1429, 1439, 1451, 1453, 1471, 1481, 1483, 1487, 1489, 1493, 1511, 1543, 1549, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1619, 1621, 1627, 1657, 1663, 1667, 1693, 1697, 1699, 1709, 1721, 1733, 1747, 1753, 1777, 1783, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1879, 1889, 1931, 1933, 1949, 1951, 1987, 1993, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2089, 2099, 2111, 2131, 2137, 2141, 2143, 2153, 2207, 2213, 2221, 2237} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    (∀ q ∈ ({653, 683, 821, 977, 983, 1021, 1061, 1153, 1193, 1213, 1277, 1279, 1291, 1321, 1373, 1423, 1433, 1447, 1459, 1499, 1523, 1531, 1553, 1559, 1613, 1637, 1669, 1723, 1741, 1759, 1787, 1801, 1871, 1877, 1901, 1907, 1913, 1973, 1979, 1997, 1999, 2003, 2053, 2087, 2113, 2129, 2161, 2179, 2203} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

-- q = 601: 3 | 11+1 and 3 | 41+1.
theorem k54_601 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1202 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1202 = (2 ^ 200) ^ 6 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7213 : 7213 ∈ P := S2 7213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7213 (by norm_num))
  have g3607 : 3607 ∈ P := S1 3607 (by norm_num) (by norm_num) (hnz (by norm_num)) 7213 g7213 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3607 g3607 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3607 g3607 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 41 g41 (by norm_num) (by norm_num)) (by norm_num)

-- q = 751: 7^2 | 4507+1.
theorem k54_751 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1502 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1502 = (2 ^ 200) ^ 7 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9013 : 9013 ∈ P := S2 9013 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9013 (by norm_num))
  have g4507 : 4507 ∈ P := S1 4507 (by norm_num) (by norm_num) (hnz (by norm_num)) 9013 g9013 (by norm_num)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 4507 g4507 (by norm_num)

-- q = 811: 3 | 5336381+1 and 3 | 2687+1.
theorem k54_811 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1622 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1622 = (2 ^ 200) ^ 8 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5336381 : 5336381 ∈ P := S2 5336381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5336381 (by norm_num))
  have g2687 : 2687 ∈ P := S1 2687 (by norm_num) (by norm_num) (hnz (by norm_num)) 5336381 g5336381 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5336381 g5336381 2687 g2687 (by norm_num) (by norm_num)) (by norm_num)

-- q = 967: 3 | 328781+1 and 3 | 1481+1.
theorem k54_967 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1934 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1934 = (2 ^ 200) ^ 9 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g328781 : 328781 ∈ P := S2 328781 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 328781 (by norm_num))
  have g1481 : 1481 ∈ P := S1 1481 (by norm_num) (by norm_num) (hnz (by norm_num)) 328781 g328781 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 328781 g328781 1481 g1481 (by norm_num) (by norm_num)) (by norm_num)

-- q = 991: 3^2 | 71+1.
theorem k54_991 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 1982 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 1982 = (2 ^ 200) ^ 9 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 9 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47569 : 47569 ∈ P := S2 47569 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47569 (by norm_num))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 47569 g47569 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)

-- q = 1009: 3 | 173+1 and 3 | 29+1.
theorem k54_1009 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2018 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2018 = (2 ^ 200) ^ 10 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12109 : 12109 ∈ P := S2 12109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12109 (by norm_num))
  have g173 : 173 ∈ P := S1 173 (by norm_num) (by norm_num) (hnz (by norm_num)) 12109 g12109 (by norm_num)
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 173 g173 29 g29 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1019: 11^2 | 207877+1.
theorem k54_1019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2038 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2038 = (2 ^ 200) ^ 10 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g207877 : 207877 ∈ P := S2 207877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 207877 (by norm_num))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 207877 g207877 (by norm_num)

-- q = 1031: 3^2 | 32993+1.
theorem k54_1031 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2062 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2062 = (2 ^ 200) ^ 10 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32993 : 32993 ∈ P := S2 32993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 32993 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 32993 g32993 (by norm_num)

-- q = 1033: 3 | 4133+1 and 3 | 78509+1.
theorem k54_1033 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2066 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2066 = (2 ^ 200) ^ 10 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4133 : 4133 ∈ P := S2 4133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4133 (by norm_num))
  have g78509 : 78509 ∈ P := S2 78509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 78509 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4133 g4133 78509 g78509 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1039: 3^2 | 4157+1.
theorem k54_1039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2078 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2078 = (2 ^ 200) ^ 10 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4157 : 4157 ∈ P := S2 4157 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4157 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4157 g4157 (by norm_num)

-- q = 1049: 3^2 | 4640777+1.
theorem k54_1049 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2098 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2098 = (2 ^ 200) ^ 10 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4640777 : 4640777 ∈ P := S2 4640777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4640777 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4640777 g4640777 (by norm_num)

-- q = 1051: 3 | 92489+1 and 3 | 3083+1.
theorem k54_1051 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2102 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2102 = (2 ^ 200) ^ 10 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g92489 : 92489 ∈ P := S2 92489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92489 (by norm_num))
  have g3083 : 3083 ∈ P := S1 3083 (by norm_num) (by norm_num) (hnz (by norm_num)) 92489 g92489 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 92489 g92489 3083 g3083 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1063: 3 | 4253+1 and 3 | 119057+1.
theorem k54_1063 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2126 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2126 = (2 ^ 200) ^ 10 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4253 : 4253 ∈ P := S2 4253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4253 (by norm_num))
  have g119057 : 119057 ∈ P := S2 119057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 119057 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4253 g4253 119057 g119057 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1069: 3^2 | 107+1.
theorem k54_1069 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2138 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2138 = (2 ^ 200) ^ 10 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25657 : 25657 ∈ P := S2 25657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 25657 (by norm_num))
  have g12829 : 12829 ∈ P := S1 12829 (by norm_num) (by norm_num) (hnz (by norm_num)) 25657 g25657 (by norm_num)
  have g1283 : 1283 ∈ P := S1 1283 (by norm_num) (by norm_num) (hnz (by norm_num)) 12829 g12829 (by norm_num)
  have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 1283 g1283 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 107 g107 (by norm_num)

-- q = 1087: 3 | 4349+1 and 3 | 29+1.
theorem k54_1087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2174 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2174 = (2 ^ 200) ^ 10 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4349 : 4349 ∈ P := S2 4349 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4349 (by norm_num))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 4349 g4349 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4349 g4349 29 g29 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1091: 3^2 | 1637+1.
theorem k54_1091 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2182 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2182 = (2 ^ 200) ^ 10 * 2 ^ 182 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 182 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13093 : 13093 ∈ P := S2 13093 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13093 (by norm_num))
  have g6547 : 6547 ∈ P := S1 6547 (by norm_num) (by norm_num) (hnz (by norm_num)) 13093 g13093 (by norm_num)
  have g1637 : 1637 ∈ P := S1 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) 6547 g6547 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1637 g1637 (by norm_num)

-- q = 1093: 3^2 | 4373+1.
theorem k54_1093 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2186 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2186 = (2 ^ 200) ^ 10 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4373 : 4373 ∈ P := S2 4373 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4373 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4373 g4373 (by norm_num)

-- q = 1097: 3 | 114089+1 and 3 | 3803+1.
theorem k54_1097 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2194 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2194 = (2 ^ 200) ^ 10 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g114089 : 114089 ∈ P := S2 114089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 114089 (by norm_num))
  have g3803 : 3803 ∈ P := S1 3803 (by norm_num) (by norm_num) (hnz (by norm_num)) 114089 g114089 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 114089 g114089 3803 g3803 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1103: 17^2 | 132361+1.
theorem k54_1103 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2206 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2206 = (2 ^ 200) ^ 11 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g132361 : 132361 ∈ P := S2 132361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 132361 (by norm_num))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 132361 g132361 (by norm_num)

-- q = 1109: 11^2 | 13309+1.
theorem k54_1109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2218 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2218 = (2 ^ 200) ^ 11 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13309 : 13309 ∈ P := S2 13309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13309 (by norm_num))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13309 g13309 (by norm_num)

-- q = 1117: 3 | 23+1 and 3 | 47+1.
theorem k54_1117 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2234 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2234 = (2 ^ 200) ^ 11 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67021 : 67021 ∈ P := S2 67021 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67021 (by norm_num))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 67021 g67021 (by norm_num)
  have g47 : 47 ∈ P := S1 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 67021 g67021 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 47 g47 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1123: 3^2 | 597437+1.
theorem k54_1123 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2246 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2246 = (2 ^ 200) ^ 11 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g597437 : 597437 ∈ P := S2 597437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 597437 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 597437 g597437 (by norm_num)

-- q = 1129: 3^2 | 4517+1.
theorem k54_1129 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2258 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2258 = (2 ^ 200) ^ 11 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4517 : 4517 ∈ P := S2 4517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4517 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4517 g4517 (by norm_num)

-- q = 1151: 3 | 36833+1 and 3 | 11+1.
theorem k54_1151 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2302 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2302 = (2 ^ 200) ^ 11 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g36833 : 36833 ∈ P := S2 36833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 36833 (by norm_num))
  have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 36833 g36833 (by norm_num)
  have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 439 g439 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 36833 g36833 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1163: 3 | 37217+1 and 3 | 37453253+1.
theorem k54_1163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2326 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2326 = (2 ^ 200) ^ 11 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37217 : 37217 ∈ P := S2 37217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37217 (by norm_num))
  have g37453253 : 37453253 ∈ P := S2 37453253 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37453253 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 37217 g37217 37453253 g37453253 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1171: 19^2 | 13152673+1.
theorem k54_1171 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2342 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2342 = (2 ^ 200) ^ 11 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13152673 : 13152673 ∈ P := S2 13152673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13152673 (by norm_num))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 13152673 g13152673 (by norm_num)

-- q = 1181: 3^2 | 1369961+1.
theorem k54_1181 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2362 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2362 = (2 ^ 200) ^ 11 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1369961 : 1369961 ∈ P := S2 1369961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1369961 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1369961 g1369961 (by norm_num)

-- q = 1187: 3^2 | 151937+1.
theorem k54_1187 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2374 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2374 = (2 ^ 200) ^ 11 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 11 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g151937 : 151937 ∈ P := S2 151937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 151937 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 151937 g151937 (by norm_num)

-- q = 1201: 3 | 2786321+1 and 3 | 11+1.
theorem k54_1201 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2402 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2402 = (2 ^ 200) ^ 12 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2786321 : 2786321 ∈ P := S2 2786321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2786321 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 2786321 g2786321 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2786321 g2786321 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1217: 19^2 | 321289+1.
theorem k54_1217 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2434 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2434 = (2 ^ 200) ^ 12 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g321289 : 321289 ∈ P := S2 321289 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 321289 (by norm_num))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 321289 g321289 (by norm_num)

-- q = 1223: 3^2 | 68489+1.
theorem k54_1223 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2446 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2446 = (2 ^ 200) ^ 12 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g68489 : 68489 ∈ P := S2 68489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 68489 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 68489 g68489 (by norm_num)

-- q = 1229: 3 | 9833+1 and 3 | 11+1.
theorem k54_1229 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2458 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2458 = (2 ^ 200) ^ 12 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9833 : 9833 ∈ P := S2 9833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 9833 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 9833 g9833 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1231: 3^2 | 34469+1.
theorem k54_1231 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2462 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2462 = (2 ^ 200) ^ 12 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g34469 : 34469 ∈ P := S2 34469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 34469 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 34469 g34469 (by norm_num)

-- q = 1237: 7 | 3265681+1 and 7 | 12277+1.
theorem k54_1237 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2474 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2474 = (2 ^ 200) ^ 12 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3265681 : 3265681 ∈ P := S2 3265681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3265681 (by norm_num))
  have g12277 : 12277 ∈ P := S1 12277 (by norm_num) (by norm_num) (hnz (by norm_num)) 3265681 g3265681 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3265681 g3265681 12277 g12277 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1249: 3^2 | 529577+1.
theorem k54_1249 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2498 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2498 = (2 ^ 200) ^ 12 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g529577 : 529577 ∈ P := S2 529577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 529577 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 529577 g529577 (by norm_num)

-- q = 1259: 3 | 28277141+1 and 3 | 1559+1.
theorem k54_1259 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2518 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2518 = (2 ^ 200) ^ 12 * 2 ^ 118 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 118 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g28277141 : 28277141 ∈ P := S2 28277141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 28277141 (by norm_num))
  have g1559 : 1559 ∈ P := S1 1559 (by norm_num) (by norm_num) (hnz (by norm_num)) 28277141 g28277141 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 28277141 g28277141 1559 g1559 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1283: 3 | 23+1 and 3 | 773147+1.
theorem k54_1283 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2566 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2566 = (2 ^ 200) ^ 12 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35564761 : 35564761 ∈ P := S2 35564761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35564761 (by norm_num))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 35564761 g35564761 (by norm_num)
  have g773147 : 773147 ∈ P := S1 773147 (by norm_num) (by norm_num) (hnz (by norm_num)) 35564761 g35564761 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 23 g23 773147 g773147 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1289: 3^2 | 10313+1.
theorem k54_1289 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2578 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2578 = (2 ^ 200) ^ 12 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10313 : 10313 ∈ P := S2 10313 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10313 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10313 g10313 (by norm_num)

-- q = 1297: 3 | 5189+1 and 3 | 83009+1.
theorem k54_1297 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2594 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2594 = (2 ^ 200) ^ 12 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 12 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5189 : 5189 ∈ P := S2 5189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5189 (by norm_num))
  have g83009 : 83009 ∈ P := S2 83009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83009 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5189 g5189 83009 g83009 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1301: 3 | 947129+1 and 3 | 131+1.
theorem k54_1301 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2602 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2602 = (2 ^ 200) ^ 13 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g947129 : 947129 ∈ P := S2 947129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 947129 (by norm_num))
  have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 947129 g947129 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 947129 g947129 131 g131 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1303: 3 | 67757+1 and 3 | 23+1.
theorem k54_1303 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2606 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2606 = (2 ^ 200) ^ 13 * 2 ^ 6 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 6 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67757 : 67757 ∈ P := S2 67757 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67757 (by norm_num))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 67757 g67757 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 67757 g67757 23 g23 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1307: 3^2 | 10979+1.
theorem k54_1307 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2614 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2614 = (2 ^ 200) ^ 13 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g109789 : 109789 ∈ P := S2 109789 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 109789 (by norm_num))
  have g10979 : 10979 ∈ P := S1 10979 (by norm_num) (by norm_num) (hnz (by norm_num)) 109789 g109789 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 10979 g10979 (by norm_num)

-- q = 1319: 3^2 | 1439+1.
theorem k54_1319 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2638 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2638 = (2 ^ 200) ^ 13 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g31657 : 31657 ∈ P := S2 31657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31657 (by norm_num))
  have g1439 : 1439 ∈ P := S1 1439 (by norm_num) (by norm_num) (hnz (by norm_num)) 31657 g31657 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1439 g1439 (by norm_num)

-- q = 1327: 3^2 | 5309+1.
theorem k54_1327 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2654 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2654 = (2 ^ 200) ^ 13 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5309 : 5309 ∈ P := S2 5309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5309 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5309 g5309 (by norm_num)

-- q = 1361: 3^2 | 157877+1.
theorem k54_1361 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2722 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2722 = (2 ^ 200) ^ 13 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g157877 : 157877 ∈ P := S2 157877 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157877 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 157877 g157877 (by norm_num)

-- q = 1367: 3 | 35427173+1 and 3 | 10253+1.
theorem k54_1367 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2734 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2734 = (2 ^ 200) ^ 13 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g35427173 : 35427173 ∈ P := S2 35427173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 35427173 (by norm_num))
  have g82021 : 82021 ∈ P := S2 82021 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 82021 (by norm_num))
  have g41011 : 41011 ∈ P := S1 41011 (by norm_num) (by norm_num) (hnz (by norm_num)) 82021 g82021 (by norm_num)
  have g10253 : 10253 ∈ P := S1 10253 (by norm_num) (by norm_num) (hnz (by norm_num)) 41011 g41011 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 35427173 g35427173 10253 g10253 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1381: 3^2 | 17+1.
theorem k54_1381 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2762 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2762 = (2 ^ 200) ^ 13 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17036017 : 17036017 ∈ P := S2 17036017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17036017 (by norm_num))
  have g8518009 : 8518009 ∈ P := S1 8518009 (by norm_num) (by norm_num) (hnz (by norm_num)) 17036017 g17036017 (by norm_num)
  have g851801 : 851801 ∈ P := S1 851801 (by norm_num) (by norm_num) (hnz (by norm_num)) 8518009 g8518009 (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 851801 g851801 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17 g17 (by norm_num)

-- q = 1399: 3^2 | 1163969+1.
theorem k54_1399 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2798 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2798 = (2 ^ 200) ^ 13 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 13 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1163969 : 1163969 ∈ P := S2 1163969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1163969 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1163969 g1163969 (by norm_num)

-- q = 1409: 3 | 11273+1 and 3 | 129629+1.
theorem k54_1409 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2818 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2818 = (2 ^ 200) ^ 14 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11273 : 11273 ∈ P := S2 11273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11273 (by norm_num))
  have g129629 : 129629 ∈ P := S2 129629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 129629 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11273 g11273 129629 g129629 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1427: 3^2 | 713501+1.
theorem k54_1427 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2854 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2854 = (2 ^ 200) ^ 14 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g713501 : 713501 ∈ P := S2 713501 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 713501 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 713501 g713501 (by norm_num)

-- q = 1429: 3^2 | 953+1.
theorem k54_1429 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2858 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2858 = (2 ^ 200) ^ 14 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5717 : 5717 ∈ P := S2 5717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5717 (by norm_num))
  have g953 : 953 ∈ P := S1 953 (by norm_num) (by norm_num) (hnz (by norm_num)) 5717 g5717 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 953 g953 (by norm_num)

-- q = 1439: 3 | 564089+1 and 3 | 18803+1.
theorem k54_1439 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2878 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2878 = (2 ^ 200) ^ 14 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g564089 : 564089 ∈ P := S2 564089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 564089 (by norm_num))
  have g18803 : 18803 ∈ P := S1 18803 (by norm_num) (by norm_num) (hnz (by norm_num)) 564089 g564089 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 564089 g564089 18803 g18803 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1451: 3 | 133493+1 and 3 | 11+1.
theorem k54_1451 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2902 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2902 = (2 ^ 200) ^ 14 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g133493 : 133493 ∈ P := S2 133493 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 133493 (by norm_num))
  have g6163849 : 6163849 ∈ P := S2 6163849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6163849 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6163849 g6163849 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 133493 g133493 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1453: 3^2 | 5813+1.
theorem k54_1453 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2906 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2906 = (2 ^ 200) ^ 14 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5813 : 5813 ∈ P := S2 5813 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5813 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5813 g5813 (by norm_num)

-- q = 1471: 3^2 | 3923+1.
theorem k54_1471 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2942 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2942 = (2 ^ 200) ^ 14 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g23537 : 23537 ∈ P := S2 23537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 23537 (by norm_num))
  have g3923 : 3923 ∈ P := S1 3923 (by norm_num) (by norm_num) (hnz (by norm_num)) 23537 g23537 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3923 g3923 (by norm_num)

-- q = 1481: 3 | 3424073+1 and 3 | 41+1.
theorem k54_1481 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2962 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2962 = (2 ^ 200) ^ 14 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3424073 : 3424073 ∈ P := S2 3424073 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3424073 (by norm_num))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 3424073 g3424073 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 3424073 g3424073 41 g41 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1483: 11^2 | 13035571+1.
theorem k54_1483 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2966 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2966 = (2 ^ 200) ^ 14 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26071141 : 26071141 ∈ P := S2 26071141 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26071141 (by norm_num))
  have g13035571 : 13035571 ∈ P := S1 13035571 (by norm_num) (by norm_num) (hnz (by norm_num)) 26071141 g26071141 (by norm_num)
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 13035571 g13035571 (by norm_num)

-- q = 1487: 3^2 | 11897+1.
theorem k54_1487 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2974 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2974 = (2 ^ 200) ^ 14 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11897 : 11897 ∈ P := S2 11897 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 11897 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11897 g11897 (by norm_num)

-- q = 1489: 3^2 | 59561+1.
theorem k54_1489 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2978 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2978 = (2 ^ 200) ^ 14 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g59561 : 59561 ∈ P := S2 59561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59561 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 59561 g59561 (by norm_num)

-- q = 1493: 3 | 47777+1 and 3 | 173189+1.
theorem k54_1493 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 2986 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 2986 = (2 ^ 200) ^ 14 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g47777 : 47777 ∈ P := S2 47777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 47777 (by norm_num))
  have g173189 : 173189 ∈ P := S2 173189 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173189 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 47777 g47777 173189 g173189 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1511: 3^2 | 2267+1.
theorem k54_1511 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3022 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3022 = (2 ^ 200) ^ 15 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18133 : 18133 ∈ P := S2 18133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 18133 (by norm_num))
  have g9067 : 9067 ∈ P := S1 9067 (by norm_num) (by norm_num) (hnz (by norm_num)) 18133 g18133 (by norm_num)
  have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 9067 g9067 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 (by norm_num)

-- q = 1543: 3^2 | 6173+1.
theorem k54_1543 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3086 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3086 = (2 ^ 200) ^ 15 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6173 : 6173 ∈ P := S2 6173 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6173 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6173 g6173 (by norm_num)

-- q = 1549: 3 | 6197+1 and 3 | 11+1.
theorem k54_1549 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3098 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3098 = (2 ^ 200) ^ 15 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6197 : 6197 ∈ P := S2 6197 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6197 (by norm_num))
  have g1033 : 1033 ∈ P := S1 1033 (by norm_num) (by norm_num) (hnz (by norm_num)) 6197 g6197 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1033 g1033 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6197 g6197 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1567: 11 | 6269+1 and 11 | 75217+1.
theorem k54_1567 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3134 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3134 = (2 ^ 200) ^ 15 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6269 : 6269 ∈ P := S2 6269 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6269 (by norm_num))
  have g75217 : 75217 ∈ P := S2 75217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 75217 (by norm_num))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 6269 g6269 75217 g75217 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1571: 3 | 691241+1 and 3 | 23+1.
theorem k54_1571 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3142 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3142 = (2 ^ 200) ^ 15 * 2 ^ 142 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 142 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g691241 : 691241 ∈ P := S2 691241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 691241 (by norm_num))
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 691241 g691241 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 691241 g691241 23 g23 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1579: 3^2 | 6317+1.
theorem k54_1579 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3158 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3158 = (2 ^ 200) ^ 15 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6317 : 6317 ∈ P := S2 6317 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6317 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6317 g6317 (by norm_num)

-- q = 1583: 3 | 5654477+1 and 3 | 29+1.
theorem k54_1583 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3166 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3166 = (2 ^ 200) ^ 15 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5654477 : 5654477 ∈ P := S2 5654477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5654477 (by norm_num))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 5654477 g5654477 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5654477 g5654477 29 g29 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1597: 3^2 | 6389+1.
theorem k54_1597 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3194 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3194 = (2 ^ 200) ^ 15 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 15 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6389 : 6389 ∈ P := S2 6389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6389 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6389 g6389 (by norm_num)

-- q = 1601: 3 | 12809+1 and 3 | 512321+1.
theorem k54_1601 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3202 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3202 = (2 ^ 200) ^ 16 * 2 ^ 2 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 2 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12809 : 12809 ∈ P := S2 12809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12809 (by norm_num))
  have g512321 : 512321 ∈ P := S2 512321 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 512321 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12809 g12809 512321 g512321 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1607: 3 | 668513+1 and 3 | 11+1.
theorem k54_1607 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3214 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3214 = (2 ^ 200) ^ 16 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g668513 : 668513 ∈ P := S2 668513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 668513 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 668513 g668513 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 668513 g668513 11 g11 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1609: 3 | 5702297+1 and 3 | 1931+1.
theorem k54_1609 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3218 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3218 = (2 ^ 200) ^ 16 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5702297 : 5702297 ∈ P := S2 5702297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5702297 (by norm_num))
  have g19309 : 19309 ∈ P := S2 19309 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19309 (by norm_num))
  have g1931 : 1931 ∈ P := S1 1931 (by norm_num) (by norm_num) (hnz (by norm_num)) 19309 g19309 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5702297 g5702297 1931 g1931 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1619: 3 | 12953+1 and 3 | 3043721+1.
theorem k54_1619 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3238 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3238 = (2 ^ 200) ^ 16 * 2 ^ 38 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 38 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12953 : 12953 ∈ P := S2 12953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12953 (by norm_num))
  have g3043721 : 3043721 ∈ P := S2 3043721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3043721 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 12953 g12953 3043721 g3043721 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1621: 3 | 26675177+1 and 3 | 137+1.
theorem k54_1621 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3242 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3242 = (2 ^ 200) ^ 16 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26675177 : 26675177 ∈ P := S2 26675177 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26675177 (by norm_num))
  have g72883 : 72883 ∈ P := S1 72883 (by norm_num) (by norm_num) (hnz (by norm_num)) 26675177 g26675177 (by norm_num)
  have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 72883 g72883 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26675177 g26675177 137 g137 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1627: 3^2 | 45557+1.
theorem k54_1627 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3254 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3254 = (2 ^ 200) ^ 16 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g45557 : 45557 ∈ P := S2 45557 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45557 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 45557 g45557 (by norm_num)

-- q = 1657: 3^2 | 26513+1.
theorem k54_1657 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3314 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3314 = (2 ^ 200) ^ 16 * 2 ^ 114 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 114 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26513 : 26513 ∈ P := S2 26513 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26513 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 26513 g26513 (by norm_num)

-- q = 1663: 3 | 6653+1 and 3 | 266081+1.
theorem k54_1663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3326 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3326 = (2 ^ 200) ^ 16 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6653 : 6653 ∈ P := S2 6653 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6653 (by norm_num))
  have g266081 : 266081 ∈ P := S2 266081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 266081 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 6653 g6653 266081 g266081 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1667: 3^2 | 38180969+1.
theorem k54_1667 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3334 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3334 = (2 ^ 200) ^ 16 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g38180969 : 38180969 ∈ P := S2 38180969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38180969 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 38180969 g38180969 (by norm_num)

-- q = 1693: 3^2 | 71+1.
theorem k54_1693 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3386 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3386 = (2 ^ 200) ^ 16 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10381477 : 10381477 ∈ P := S2 10381477 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10381477 (by norm_num))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 10381477 g10381477 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)

-- q = 1697: 3 | 13577+1 and 3 | 1622333+1.
theorem k54_1697 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3394 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3394 = (2 ^ 200) ^ 16 * 2 ^ 194 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 194 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13577 : 13577 ∈ P := S2 13577 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13577 (by norm_num))
  have g1622333 : 1622333 ∈ P := S2 1622333 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1622333 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 13577 g13577 1622333 g1622333 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1699: 3 | 67961+1 and 3 | 2039+1.
theorem k54_1699 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3398 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3398 = (2 ^ 200) ^ 16 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 16 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g67961 : 67961 ∈ P := S2 67961 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 67961 (by norm_num))
  have g20389 : 20389 ∈ P := S2 20389 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20389 (by norm_num))
  have g2039 : 2039 ∈ P := S1 2039 (by norm_num) (by norm_num) (hnz (by norm_num)) 20389 g20389 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 67961 g67961 2039 g2039 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1709: 41^2 | 205081+1.
theorem k54_1709 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3418 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3418 = (2 ^ 200) ^ 17 * 2 ^ 18 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 18 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g205081 : 205081 ∈ P := S2 205081 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 205081 (by norm_num))
  exact S6 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 205081 g205081 (by norm_num)

-- q = 1721: 3^2 | 251+1.
theorem k54_1721 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3442 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3442 = (2 ^ 200) ^ 17 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g96377 : 96377 ∈ P := S2 96377 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 96377 (by norm_num))
  have g16063 : 16063 ∈ P := S1 16063 (by norm_num) (by norm_num) (hnz (by norm_num)) 96377 g96377 (by norm_num)
  have g251 : 251 ∈ P := S1 251 (by norm_num) (by norm_num) (hnz (by norm_num)) 16063 g16063 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 251 g251 (by norm_num)

-- q = 1733: 3^2 | 71+1.
theorem k54_1733 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3466 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3466 = (2 ^ 200) ^ 17 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1060597 : 1060597 ∈ P := S2 1060597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1060597 (by norm_num))
  have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 1060597 g1060597 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 71 g71 (by norm_num)

-- q = 1747: 3^2 | 27953+1.
theorem k54_1747 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3494 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3494 = (2 ^ 200) ^ 17 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g27953 : 27953 ∈ P := S2 27953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 27953 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 27953 g27953 (by norm_num)

-- q = 1753: 11^2 | 15840109+1.
theorem k54_1753 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3506 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3506 = (2 ^ 200) ^ 17 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15840109 : 15840109 ∈ P := S2 15840109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 15840109 (by norm_num))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 15840109 g15840109 (by norm_num)

-- q = 1777: 3^2 | 7109+1.
theorem k54_1777 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3554 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3554 = (2 ^ 200) ^ 17 * 2 ^ 154 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 154 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7109 : 7109 ∈ P := S2 7109 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7109 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7109 g7109 (by norm_num)

-- q = 1783: 3^2 | 1889981+1.
theorem k54_1783 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3566 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3566 = (2 ^ 200) ^ 17 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1889981 : 1889981 ∈ P := S2 1889981 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1889981 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1889981 g1889981 (by norm_num)

-- q = 1789: 79 | 157+1 and 79 | 1867717+1.
theorem k54_1789 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3578 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3578 = (2 ^ 200) ^ 17 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (hnz (by norm_num)) 313 g313 (by norm_num)
  have g1867717 : 1867717 ∈ P := S2 1867717 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1867717 (by norm_num))
  exact absurd (S3 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 157 g157 1867717 g1867717 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1811: 3^2 | 14489+1.
theorem k54_1811 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3622 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3622 = (2 ^ 200) ^ 18 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g14489 : 14489 ∈ P := S2 14489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 14489 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 14489 g14489 (by norm_num)

-- q = 1823: 3^2 | 58337+1.
theorem k54_1823 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3646 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3646 = (2 ^ 200) ^ 18 * 2 ^ 46 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 46 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g58337 : 58337 ∈ P := S2 58337 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 58337 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 58337 g58337 (by norm_num)

-- q = 1831: 3^2 | 2267+1.
theorem k54_1831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3662 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3662 = (2 ^ 200) ^ 18 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g95213 : 95213 ∈ P := S2 95213 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 95213 (by norm_num))
  have g2267 : 2267 ∈ P := S1 2267 (by norm_num) (by norm_num) (hnz (by norm_num)) 95213 g95213 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2267 g2267 (by norm_num)

-- q = 1847: 11^2 | 125597+1.
theorem k54_1847 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3694 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3694 = (2 ^ 200) ^ 18 * 2 ^ 94 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 94 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g125597 : 125597 ∈ P := S2 125597 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 125597 (by norm_num))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 125597 g125597 (by norm_num)

-- q = 1861: 7^2 | 2009881+1.
theorem k54_1861 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3722 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3722 = (2 ^ 200) ^ 18 * 2 ^ 122 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 122 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2009881 : 2009881 ∈ P := S2 2009881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2009881 (by norm_num))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2009881 g2009881 (by norm_num)

-- q = 1867: 3^2 | 4481+1.
theorem k54_1867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3734 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3734 = (2 ^ 200) ^ 18 * 2 ^ 134 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 134 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g44809 : 44809 ∈ P := S2 44809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44809 (by norm_num))
  have g4481 : 4481 ∈ P := S1 4481 (by norm_num) (by norm_num) (hnz (by norm_num)) 44809 g44809 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 4481 g4481 (by norm_num)

-- q = 1873: 13^2 | 44953+1.
theorem k54_1873 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3746 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3746 = (2 ^ 200) ^ 18 * 2 ^ 146 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 146 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g44953 : 44953 ∈ P := S2 44953 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44953 (by norm_num))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 44953 g44953 (by norm_num)

-- q = 1879: 3^2 | 179+1.
theorem k54_1879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3758 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3758 = (2 ^ 200) ^ 18 * 2 ^ 158 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 158 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7517 : 7517 ∈ P := S2 7517 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7517 (by norm_num))
  have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 7517 g7517 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 179 g179 (by norm_num)

-- q = 1889: 3^2 | 30979601+1.
theorem k54_1889 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3778 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3778 = (2 ^ 200) ^ 18 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 18 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g30979601 : 30979601 ∈ P := S2 30979601 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 30979601 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 30979601 g30979601 (by norm_num)

-- q = 1931: 3^2 | 1871+1.
theorem k54_1931 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3862 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3862 = (2 ^ 200) ^ 19 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8550469 : 8550469 ∈ P := S2 8550469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8550469 (by norm_num))
  have g1871 : 1871 ∈ P := S1 1871 (by norm_num) (by norm_num) (hnz (by norm_num)) 8550469 g8550469 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1871 g1871 (by norm_num)

-- q = 1933: 3 | 1721+1 and 3 | 41+1.
theorem k54_1933 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3866 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3866 = (2 ^ 200) ^ 19 * 2 ^ 66 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 66 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g533509 : 533509 ∈ P := S2 533509 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 533509 (by norm_num))
  have g1721 : 1721 ∈ P := S1 1721 (by norm_num) (by norm_num) (hnz (by norm_num)) 533509 g533509 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 1721 g1721 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1721 g1721 41 g41 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1949: 3 | 5769041+1 and 3 | 26818241+1.
theorem k54_1949 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3898 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3898 = (2 ^ 200) ^ 19 * 2 ^ 98 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 98 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5769041 : 5769041 ∈ P := S2 5769041 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5769041 (by norm_num))
  have g26818241 : 26818241 ∈ P := S2 26818241 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26818241 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5769041 g5769041 26818241 g26818241 (by norm_num) (by norm_num)) (by norm_num)

-- q = 1951: 3^2 | 54629+1.
theorem k54_1951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3902 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3902 = (2 ^ 200) ^ 19 * 2 ^ 102 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 102 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54629 : 54629 ∈ P := S2 54629 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 54629 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 54629 g54629 (by norm_num)

-- q = 1987: 3^2 | 53+1.
theorem k54_1987 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3974 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3974 = (2 ^ 200) ^ 19 * 2 ^ 174 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 174 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7949 : 7949 ∈ P := S2 7949 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7949 (by norm_num))
  have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 7949 g7949 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 53 g53 (by norm_num)

-- q = 1993: 3^2 | 1299437+1.
theorem k54_1993 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 3986 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 3986 = (2 ^ 200) ^ 19 * 2 ^ 186 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 186 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1299437 : 1299437 ∈ P := S2 1299437 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1299437 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1299437 g1299437 (by norm_num)

-- q = 2011: 3^2 | 1097+1.
theorem k54_2011 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4022 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4022 = (2 ^ 200) ^ 20 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g24133 : 24133 ∈ P := S2 24133 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24133 (by norm_num))
  have g1097 : 1097 ∈ P := S1 1097 (by norm_num) (by norm_num) (hnz (by norm_num)) 24133 g24133 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1097 g1097 (by norm_num)

-- q = 2017: 3^2 | 269+1.
theorem k54_2017 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4034 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4034 = (2 ^ 200) ^ 20 * 2 ^ 34 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 34 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8069 : 8069 ∈ P := S2 8069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8069 (by norm_num))
  have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 8069 g8069 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 269 g269 (by norm_num)

-- q = 2027: 3^2 | 16217+1.
theorem k54_2027 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4054 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4054 = (2 ^ 200) ^ 20 * 2 ^ 54 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 54 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16217 : 16217 ∈ P := S2 16217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16217 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16217 g16217 (by norm_num)

-- q = 2029: 3^2 | 8117+1.
theorem k54_2029 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4058 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4058 = (2 ^ 200) ^ 20 * 2 ^ 58 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 58 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8117 : 8117 ∈ P := S2 8117 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8117 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8117 g8117 (by norm_num)

-- q = 2039: 3^2 | 2447+1.
theorem k54_2039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4078 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4078 = (2 ^ 200) ^ 20 * 2 ^ 78 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 78 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g24469 : 24469 ∈ P := S2 24469 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 24469 (by norm_num))
  have g2447 : 2447 ∈ P := S1 2447 (by norm_num) (by norm_num) (hnz (by norm_num)) 24469 g24469 (by norm_num)
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2447 g2447 (by norm_num)

-- q = 2063: 3 | 11+1 and 3 | 7877+1.
theorem k54_2063 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4126 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4126 = (2 ^ 200) ^ 20 * 2 ^ 126 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 126 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g173293 : 173293 ∈ P := S2 173293 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 173293 (by norm_num))
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 173293 g173293 (by norm_num)
  have g7877 : 7877 ∈ P := S1 7877 (by norm_num) (by norm_num) (hnz (by norm_num)) 173293 g173293 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 11 g11 7877 g7877 (by norm_num) (by norm_num)) (by norm_num)

-- q = 2069: 3^2 | 41381+1.
theorem k54_2069 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4138 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4138 = (2 ^ 200) ^ 20 * 2 ^ 138 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 138 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41381 : 41381 ∈ P := S2 41381 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41381 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41381 g41381 (by norm_num)

-- q = 2081: 3 | 41621+1 and 3 | 665921+1.
theorem k54_2081 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4162 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4162 = (2 ^ 200) ^ 20 * 2 ^ 162 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 162 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g41621 : 41621 ∈ P := S2 41621 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 41621 (by norm_num))
  have g665921 : 665921 ∈ P := S2 665921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 665921 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 41621 g41621 665921 g665921 (by norm_num) (by norm_num)) (by norm_num)

-- q = 2083: 3 | 5082521+1 and 3 | 101+1.
theorem k54_2083 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4166 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4166 = (2 ^ 200) ^ 20 * 2 ^ 166 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 166 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5082521 : 5082521 ∈ P := S2 5082521 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5082521 (by norm_num))
  have g101 : 101 ∈ P := S1 101 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 5082521 g5082521 101 g101 (by norm_num) (by norm_num)) (by norm_num)

-- q = 2089: 3 | 83561+1 and 3 | 23+1.
theorem k54_2089 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4178 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4178 = (2 ^ 200) ^ 20 * 2 ^ 178 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 178 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g83561 : 83561 ∈ P := S2 83561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 83561 (by norm_num))
  have g733 : 733 ∈ P := S1 733 (by norm_num) (by norm_num) (hnz (by norm_num)) 83561 g83561 (by norm_num)
  have g367 : 367 ∈ P := S1 367 (by norm_num) (by norm_num) (hnz (by norm_num)) 733 g733 (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 367 g367 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 83561 g83561 23 g23 (by norm_num) (by norm_num)) (by norm_num)

-- q = 2099: 3^2 | 92357+1.
theorem k54_2099 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4198 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4198 = (2 ^ 200) ^ 20 * 2 ^ 198 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 20 * 2 ^ 198 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g92357 : 92357 ∈ P := S2 92357 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 92357 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 92357 g92357 (by norm_num)

-- q = 2111: 3 | 16889+1 and 3 | 563+1.
theorem k54_2111 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4222 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4222 = (2 ^ 200) ^ 21 * 2 ^ 22 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 22 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16889 : 16889 ∈ P := S2 16889 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 16889 (by norm_num))
  have g563 : 563 ∈ P := S1 563 (by norm_num) (by norm_num) (hnz (by norm_num)) 16889 g16889 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 16889 g16889 563 g563 (by norm_num) (by norm_num)) (by norm_num)

-- q = 2131: 3^2 | 33584561+1.
theorem k54_2131 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4262 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4262 = (2 ^ 200) ^ 21 * 2 ^ 62 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 62 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g33584561 : 33584561 ∈ P := S2 33584561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33584561 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 33584561 g33584561 (by norm_num)

-- q = 2137: 3^2 | 1162529+1.
theorem k54_2137 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4274 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4274 = (2 ^ 200) ^ 21 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1162529 : 1162529 ∈ P := S2 1162529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1162529 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 1162529 g1162529 (by norm_num)

-- q = 2141: 3 | 2001407+1 and 3 | 41+1.
theorem k54_2141 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4282 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4282 = (2 ^ 200) ^ 21 * 2 ^ 82 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 82 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g20014069 : 20014069 ∈ P := S2 20014069 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 20014069 (by norm_num))
  have g2001407 : 2001407 ∈ P := S1 2001407 (by norm_num) (by norm_num) (hnz (by norm_num)) 20014069 g20014069 (by norm_num)
  have g1303 : 1303 ∈ P := S1 1303 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001407 g2001407 (by norm_num)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 1303 g1303 (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 163 g163 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 2001407 g2001407 41 g41 (by norm_num) (by norm_num)) (by norm_num)

-- q = 2143: 3 | 8573+1 and 3 | 17186861+1.
theorem k54_2143 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4286 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4286 = (2 ^ 200) ^ 21 * 2 ^ 86 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 86 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8573 : 8573 ∈ P := S2 8573 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8573 (by norm_num))
  have g17186861 : 17186861 ∈ P := S2 17186861 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17186861 (by norm_num))
  exact absurd (S3 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 8573 g8573 17186861 g17186861 (by norm_num) (by norm_num)) (by norm_num)

-- q = 2153: 7 | 51673+1 and 7 | 13+1.
theorem k54_2153 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4306 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4306 = (2 ^ 200) ^ 21 * 2 ^ 106 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 106 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g51673 : 51673 ∈ P := S2 51673 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 51673 (by norm_num))
  have g3691 : 3691 ∈ P := S1 3691 (by norm_num) (by norm_num) (hnz (by norm_num)) 51673 g51673 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 3691 g3691 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 51673 g51673 13 g13 (by norm_num) (by norm_num)) (by norm_num)

-- q = 2207: 3^2 | 17657+1.
theorem k54_2207 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4414 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4414 = (2 ^ 200) ^ 22 * 2 ^ 14 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 14 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17657 : 17657 ∈ P := S2 17657 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17657 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 17657 g17657 (by norm_num)

-- q = 2213: 7 | 398341+1 and 7 | 1513693+1.
theorem k54_2213 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4426 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4426 = (2 ^ 200) ^ 22 * 2 ^ 26 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 26 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398341 : 398341 ∈ P := S2 398341 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 398341 (by norm_num))
  have g1513693 : 1513693 ∈ P := S2 1513693 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1513693 (by norm_num))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 398341 g398341 1513693 g1513693 (by norm_num) (by norm_num)) (by norm_num)

-- q = 2221: 3^2 | 7658009+1.
theorem k54_2221 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4442 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4442 = (2 ^ 200) ^ 22 * 2 ^ 42 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 42 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7658009 : 7658009 ∈ P := S2 7658009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7658009 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 7658009 g7658009 (by norm_num)

-- q = 2237: 3^2 | 393713+1.
theorem k54_2237 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ 4474 + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP (hK5 4) E
  rw [show (2:ℕ) ^ 4474 = (2 ^ 200) ^ 22 * 2 ^ 74 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 74 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g393713 : 393713 ∈ P := S2 393713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 393713 (by norm_num))
  exact S6 3 (by norm_num) (by norm_num) (hnz (by norm_num)) 393713 g393713 (by norm_num)

set_option maxHeartbeats 4000000 in
theorem s54_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) :
    ∀ q ∈ ({601, 751, 811, 967, 991, 1009, 1019, 1031, 1033, 1039, 1049, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1163} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_601 hP E (tpd (d := 1202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_751 hP E (tpd (d := 1502) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_811 hP E (tpd (d := 1622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_967 hP E (tpd (d := 1934) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_991 hP E (tpd (d := 1982) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1009 hP E (tpd (d := 2018) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1019 hP E (tpd (d := 2038) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1031 hP E (tpd (d := 2062) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1033 hP E (tpd (d := 2066) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1039 hP E (tpd (d := 2078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1049 hP E (tpd (d := 2098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1051 hP E (tpd (d := 2102) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1063 hP E (tpd (d := 2126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1069 hP E (tpd (d := 2138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1087 hP E (tpd (d := 2174) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1091 hP E (tpd (d := 2182) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1093 hP E (tpd (d := 2186) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1097 hP E (tpd (d := 2194) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1103 hP E (tpd (d := 2206) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1109 hP E (tpd (d := 2218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1117 hP E (tpd (d := 2234) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1123 hP E (tpd (d := 2246) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1129 hP E (tpd (d := 2258) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1151 hP E (tpd (d := 2302) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1163 hP E (tpd (d := 2326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) :
    ∀ q ∈ ({1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1283, 1289, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367, 1381, 1399, 1409, 1427} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1171 hP E (tpd (d := 2342) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1181 hP E (tpd (d := 2362) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1187 hP E (tpd (d := 2374) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1201 hP E (tpd (d := 2402) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1217 hP E (tpd (d := 2434) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1223 hP E (tpd (d := 2446) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1229 hP E (tpd (d := 2458) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1231 hP E (tpd (d := 2462) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1237 hP E (tpd (d := 2474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1249 hP E (tpd (d := 2498) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1259 hP E (tpd (d := 2518) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1283 hP E (tpd (d := 2566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1289 hP E (tpd (d := 2578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1297 hP E (tpd (d := 2594) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1301 hP E (tpd (d := 2602) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1303 hP E (tpd (d := 2606) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1307 hP E (tpd (d := 2614) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1319 hP E (tpd (d := 2638) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1327 hP E (tpd (d := 2654) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1361 hP E (tpd (d := 2722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1367 hP E (tpd (d := 2734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1381 hP E (tpd (d := 2762) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1399 hP E (tpd (d := 2798) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1409 hP E (tpd (d := 2818) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1427 hP E (tpd (d := 2854) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) :
    ∀ q ∈ ({1429, 1439, 1451, 1453, 1471, 1481, 1483, 1487, 1489, 1493, 1511, 1543, 1549, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1619, 1621, 1627, 1657} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1429 hP E (tpd (d := 2858) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1439 hP E (tpd (d := 2878) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1451 hP E (tpd (d := 2902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1453 hP E (tpd (d := 2906) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1471 hP E (tpd (d := 2942) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1481 hP E (tpd (d := 2962) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1483 hP E (tpd (d := 2966) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1487 hP E (tpd (d := 2974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1489 hP E (tpd (d := 2978) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1493 hP E (tpd (d := 2986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1511 hP E (tpd (d := 3022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1543 hP E (tpd (d := 3086) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1549 hP E (tpd (d := 3098) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1567 hP E (tpd (d := 3134) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1571 hP E (tpd (d := 3142) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1579 hP E (tpd (d := 3158) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1583 hP E (tpd (d := 3166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1597 hP E (tpd (d := 3194) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1601 hP E (tpd (d := 3202) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1607 hP E (tpd (d := 3214) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1609 hP E (tpd (d := 3218) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1619 hP E (tpd (d := 3238) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1621 hP E (tpd (d := 3242) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1627 hP E (tpd (d := 3254) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1657 hP E (tpd (d := 3314) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) :
    ∀ q ∈ ({1663, 1667, 1693, 1697, 1699, 1709, 1721, 1733, 1747, 1753, 1777, 1783, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1879, 1889, 1931, 1933, 1949} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1663 hP E (tpd (d := 3326) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1667 hP E (tpd (d := 3334) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1693 hP E (tpd (d := 3386) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1697 hP E (tpd (d := 3394) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1699 hP E (tpd (d := 3398) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1709 hP E (tpd (d := 3418) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1721 hP E (tpd (d := 3442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1733 hP E (tpd (d := 3466) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1747 hP E (tpd (d := 3494) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1753 hP E (tpd (d := 3506) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1777 hP E (tpd (d := 3554) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1783 hP E (tpd (d := 3566) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1789 hP E (tpd (d := 3578) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1811 hP E (tpd (d := 3622) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1823 hP E (tpd (d := 3646) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1831 hP E (tpd (d := 3662) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1847 hP E (tpd (d := 3694) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1861 hP E (tpd (d := 3722) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1867 hP E (tpd (d := 3734) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1873 hP E (tpd (d := 3746) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1879 hP E (tpd (d := 3758) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1889 hP E (tpd (d := 3778) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1931 hP E (tpd (d := 3862) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1933 hP E (tpd (d := 3866) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1949 hP E (tpd (d := 3898) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) :
    ∀ q ∈ ({1951, 1987, 1993, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2089, 2099, 2111, 2131, 2137, 2141, 2143, 2153, 2207, 2213, 2221, 2237} : Finset ℕ), ¬ q ∣ m := by
  intro q hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k54_1951 hP E (tpd (d := 3902) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1987 hP E (tpd (d := 3974) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_1993 hP E (tpd (d := 3986) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2011 hP E (tpd (d := 4022) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2017 hP E (tpd (d := 4034) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2027 hP E (tpd (d := 4054) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2029 hP E (tpd (d := 4058) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2039 hP E (tpd (d := 4078) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2063 hP E (tpd (d := 4126) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2069 hP E (tpd (d := 4138) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2081 hP E (tpd (d := 4162) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2083 hP E (tpd (d := 4166) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2089 hP E (tpd (d := 4178) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2099 hP E (tpd (d := 4198) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2111 hP E (tpd (d := 4222) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2131 hP E (tpd (d := 4262) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2137 hP E (tpd (d := 4274) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2141 hP E (tpd (d := 4282) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2143 hP E (tpd (d := 4286) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2153 hP E (tpd (d := 4306) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2207 hP E (tpd (d := 4414) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2213 hP E (tpd (d := 4426) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2221 hP E (tpd (d := 4442) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))
  · exact k54_2237 hP E (tpd (d := 4474) (by have h' := mod_of_dvd_two_mod_four hd (by norm_num) h4; norm_num at h'; exact h'))

set_option maxHeartbeats 4000000 in
theorem s54 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) :
    ∀ q ∈ ({601, 751, 811, 967, 991, 1009, 1019, 1031, 1033, 1039, 1049, 1051, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1163, 1171, 1181, 1187, 1201, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1283, 1289, 1297, 1301, 1303, 1307, 1319, 1327, 1361, 1367, 1381, 1399, 1409, 1427, 1429, 1439, 1451, 1453, 1471, 1481, 1483, 1487, 1489, 1493, 1511, 1543, 1549, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1619, 1621, 1627, 1657, 1663, 1667, 1693, 1697, 1699, 1709, 1721, 1733, 1747, 1753, 1777, 1783, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1873, 1879, 1889, 1931, 1933, 1949, 1951, 1987, 1993, 2011, 2017, 2027, 2029, 2039, 2063, 2069, 2081, 2083, 2089, 2099, 2111, 2131, 2137, 2141, 2143, 2153, 2207, 2213, 2221, 2237} : Finset ℕ), ¬ q ∣ m := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s54_0 hP E h4 601 (by simp)
  · exact s54_0 hP E h4 751 (by simp)
  · exact s54_0 hP E h4 811 (by simp)
  · exact s54_0 hP E h4 967 (by simp)
  · exact s54_0 hP E h4 991 (by simp)
  · exact s54_0 hP E h4 1009 (by simp)
  · exact s54_0 hP E h4 1019 (by simp)
  · exact s54_0 hP E h4 1031 (by simp)
  · exact s54_0 hP E h4 1033 (by simp)
  · exact s54_0 hP E h4 1039 (by simp)
  · exact s54_0 hP E h4 1049 (by simp)
  · exact s54_0 hP E h4 1051 (by simp)
  · exact s54_0 hP E h4 1063 (by simp)
  · exact s54_0 hP E h4 1069 (by simp)
  · exact s54_0 hP E h4 1087 (by simp)
  · exact s54_0 hP E h4 1091 (by simp)
  · exact s54_0 hP E h4 1093 (by simp)
  · exact s54_0 hP E h4 1097 (by simp)
  · exact s54_0 hP E h4 1103 (by simp)
  · exact s54_0 hP E h4 1109 (by simp)
  · exact s54_0 hP E h4 1117 (by simp)
  · exact s54_0 hP E h4 1123 (by simp)
  · exact s54_0 hP E h4 1129 (by simp)
  · exact s54_0 hP E h4 1151 (by simp)
  · exact s54_0 hP E h4 1163 (by simp)
  · exact s54_1 hP E h4 1171 (by simp)
  · exact s54_1 hP E h4 1181 (by simp)
  · exact s54_1 hP E h4 1187 (by simp)
  · exact s54_1 hP E h4 1201 (by simp)
  · exact s54_1 hP E h4 1217 (by simp)
  · exact s54_1 hP E h4 1223 (by simp)
  · exact s54_1 hP E h4 1229 (by simp)
  · exact s54_1 hP E h4 1231 (by simp)
  · exact s54_1 hP E h4 1237 (by simp)
  · exact s54_1 hP E h4 1249 (by simp)
  · exact s54_1 hP E h4 1259 (by simp)
  · exact s54_1 hP E h4 1283 (by simp)
  · exact s54_1 hP E h4 1289 (by simp)
  · exact s54_1 hP E h4 1297 (by simp)
  · exact s54_1 hP E h4 1301 (by simp)
  · exact s54_1 hP E h4 1303 (by simp)
  · exact s54_1 hP E h4 1307 (by simp)
  · exact s54_1 hP E h4 1319 (by simp)
  · exact s54_1 hP E h4 1327 (by simp)
  · exact s54_1 hP E h4 1361 (by simp)
  · exact s54_1 hP E h4 1367 (by simp)
  · exact s54_1 hP E h4 1381 (by simp)
  · exact s54_1 hP E h4 1399 (by simp)
  · exact s54_1 hP E h4 1409 (by simp)
  · exact s54_1 hP E h4 1427 (by simp)
  · exact s54_2 hP E h4 1429 (by simp)
  · exact s54_2 hP E h4 1439 (by simp)
  · exact s54_2 hP E h4 1451 (by simp)
  · exact s54_2 hP E h4 1453 (by simp)
  · exact s54_2 hP E h4 1471 (by simp)
  · exact s54_2 hP E h4 1481 (by simp)
  · exact s54_2 hP E h4 1483 (by simp)
  · exact s54_2 hP E h4 1487 (by simp)
  · exact s54_2 hP E h4 1489 (by simp)
  · exact s54_2 hP E h4 1493 (by simp)
  · exact s54_2 hP E h4 1511 (by simp)
  · exact s54_2 hP E h4 1543 (by simp)
  · exact s54_2 hP E h4 1549 (by simp)
  · exact s54_2 hP E h4 1567 (by simp)
  · exact s54_2 hP E h4 1571 (by simp)
  · exact s54_2 hP E h4 1579 (by simp)
  · exact s54_2 hP E h4 1583 (by simp)
  · exact s54_2 hP E h4 1597 (by simp)
  · exact s54_2 hP E h4 1601 (by simp)
  · exact s54_2 hP E h4 1607 (by simp)
  · exact s54_2 hP E h4 1609 (by simp)
  · exact s54_2 hP E h4 1619 (by simp)
  · exact s54_2 hP E h4 1621 (by simp)
  · exact s54_2 hP E h4 1627 (by simp)
  · exact s54_2 hP E h4 1657 (by simp)
  · exact s54_3 hP E h4 1663 (by simp)
  · exact s54_3 hP E h4 1667 (by simp)
  · exact s54_3 hP E h4 1693 (by simp)
  · exact s54_3 hP E h4 1697 (by simp)
  · exact s54_3 hP E h4 1699 (by simp)
  · exact s54_3 hP E h4 1709 (by simp)
  · exact s54_3 hP E h4 1721 (by simp)
  · exact s54_3 hP E h4 1733 (by simp)
  · exact s54_3 hP E h4 1747 (by simp)
  · exact s54_3 hP E h4 1753 (by simp)
  · exact s54_3 hP E h4 1777 (by simp)
  · exact s54_3 hP E h4 1783 (by simp)
  · exact s54_3 hP E h4 1789 (by simp)
  · exact s54_3 hP E h4 1811 (by simp)
  · exact s54_3 hP E h4 1823 (by simp)
  · exact s54_3 hP E h4 1831 (by simp)
  · exact s54_3 hP E h4 1847 (by simp)
  · exact s54_3 hP E h4 1861 (by simp)
  · exact s54_3 hP E h4 1867 (by simp)
  · exact s54_3 hP E h4 1873 (by simp)
  · exact s54_3 hP E h4 1879 (by simp)
  · exact s54_3 hP E h4 1889 (by simp)
  · exact s54_3 hP E h4 1931 (by simp)
  · exact s54_3 hP E h4 1933 (by simp)
  · exact s54_3 hP E h4 1949 (by simp)
  · exact s54_4 hP E h4 1951 (by simp)
  · exact s54_4 hP E h4 1987 (by simp)
  · exact s54_4 hP E h4 1993 (by simp)
  · exact s54_4 hP E h4 2011 (by simp)
  · exact s54_4 hP E h4 2017 (by simp)
  · exact s54_4 hP E h4 2027 (by simp)
  · exact s54_4 hP E h4 2029 (by simp)
  · exact s54_4 hP E h4 2039 (by simp)
  · exact s54_4 hP E h4 2063 (by simp)
  · exact s54_4 hP E h4 2069 (by simp)
  · exact s54_4 hP E h4 2081 (by simp)
  · exact s54_4 hP E h4 2083 (by simp)
  · exact s54_4 hP E h4 2089 (by simp)
  · exact s54_4 hP E h4 2099 (by simp)
  · exact s54_4 hP E h4 2111 (by simp)
  · exact s54_4 hP E h4 2131 (by simp)
  · exact s54_4 hP E h4 2137 (by simp)
  · exact s54_4 hP E h4 2141 (by simp)
  · exact s54_4 hP E h4 2143 (by simp)
  · exact s54_4 hP E h4 2153 (by simp)
  · exact s54_4 hP E h4 2207 (by simp)
  · exact s54_4 hP E h4 2213 (by simp)
  · exact s54_4 hP E h4 2221 (by simp)
  · exact s54_4 hP E h4 2237 (by simp)

-- Section 2. The step.

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hS he h4 hbig hsv h15 h25 h27 hL h3 h5' => ?_⟩
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have hns := s54 hP E h4
  by_cases hx : ∃ q ∈ ({653, 683, 821, 977, 983, 1021, 1061, 1153, 1193, 1213, 1277, 1279, 1291, 1321, 1373, 1423, 1433, 1447, 1459, 1499, 1523, 1531, 1553, 1559, 1613, 1637, 1669, 1723, 1741, 1759, 1787, 1801, 1871, 1877, 1901, 1907, 1913, 1973, 1979, 1997, 1999, 2003, 2053, 2087, 2113, 2129, 2161, 2179, 2203} : Finset ℕ), q ∣ padicValNat 2 n
  · have := h1 n h hS he h4 hbig hsv h15 h25 h27 hL h3 h5' hns hx
    omega
  · simp only [not_exists, not_and] at hx
    have := h2 n h hS he h4 hbig hsv h15 h25 h27 hL h3 h5' hns hx
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
