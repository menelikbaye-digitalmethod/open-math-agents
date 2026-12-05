import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1
-- Credit: @muhuuh
--
-- The step: 5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the
-- parent conditions, the sieve up to 3600 with 186 open primes R, and some prime 7..3600 (necessarily in R) divides a.
--
-- PROVED BELOW (two_sup, ak_<i>): if q is odd and q | a, then 2^(2q) + 1 | 2^a + 1 (a / (2q) is odd). Aurifeuillian
-- factorization: 2^(2q) + 1 = L * M, L = 2^q - 2^((q+1)/2) + 1, M = 2^q + 2^((q+1)/2) + 1.
-- If q = 7 mod 8 then L = 2 mod 3, 5 | M and M/5 = 2 mod 3 (5 divides neither L nor M/5); if q = 5 mod 8 the same
-- holds with L and M swapped. The two numbers are coprime, and each has a prime factor = 2 mod 3 (exists_prime_mod3);
-- both primes are odd, differ from 5 and divide 2^a + 1, so both are simple primes p of n with 3 | p + 1:
-- two suppliers of 3, which the balance equation forbids (facts). This kills the 96 primes q = 5, 7 mod 8 of R.
-- The same two-supplier argument works with X = r, Y = (2^(2q) + 1) / (5 r) for a known factor r = 2 mod 3 of
-- 2^(2q) + 1 (factordb; only divisibility, residues and coprimality are used, r need not be proved prime):
-- 82 more primes q = 1, 3 mod 8: 457 (r = 6196333979234679466021864314534473), 521 (r = 16673), 547 (r = 67887077), 563 (r = 51797), 587 (r = 2434616217281), 593 (r = 23360190343863455255753897), 643 (r = 5926025872693688636842717229), 683 (r = 4247404264818657138999305956174050798533446150193040233), 761 (r = 1567661), 857 (r = 6871169125116761), 883 (r = 3533), 907 (r = 267301538121080056247956934369), 947 (r = 189401), 953 (r = 2809306768001), 977 (r = 415313933724293297909), 1009 (r = 1291942943772106529500099325194662891337468227487983754043873), 1091 (r = 2070456161), 1153 (r = 109361035361), 1193 (r = 55665356141), 1201 (r = 2786321), 1259 (r = 28277141), 1283 (r = 790966569629), 1291 (r = 5024694586458429351986046167371826130316951956646312584533), 1307 (r = 684869), 1321 (r = 57179215517), 1433 (r = 44461655778705001209464244077), 1451 (r = 133493), 1459 (r = 30277164043193), 1483 (r = 88843448429056637), 1499 (r = 36123396542237915182866917), 1523 (r = 108020109149), 1531 (r = 108970457), 1553 (r = 16733127737), 1571 (r = 691241), 1609 (r = 5702297), 1787 (r = 264375929), 1801 (r = 23233706849), 1867 (r = 4382669950152869), 1907 (r = 948679334770882116578007929), 1913 (r = 1591150987961), 2003 (r = 250739578049), 2017 (r = 8069), 2089 (r = 83561), 2113 (r = 1216494706859915129), 2129 (r = 451991976928000319496195197770521473), 2153 (r = 272492464241), 2203 (r = 379808347181), 2243 (r = 71777), 2273 (r = 2970352275668777), 2281 (r = 26271537357151066722738558929), 2377 (r = 237701), 2473 (r = 30018999965790886153076440284533), 2521 (r = 61260733613), 2579 (r = 1482128893649), 2593 (r = 19115597), 2633 (r = 32059409), 2689 (r = 8218347677), 2729 (r = 54581), 2753 (r = 5629070695637), 2819 (r = 293177), 2843 (r = 45021749), 2851 (r = 250889), 2897 (r = 2204128525673029019500650719633), 2971 (r = 125579422939736807686037), 3011 (r = 1838247862229), 3019 (r = 3034173155873), 3041 (r = 27355152184604175317), 3049 (r = 12197), 3067 (r = 12269), 3083 (r = 39825936273533), 3089 (r = 27180876491110995953021), 3121 (r = 162293), 3169 (r = 126761), 3203 (r = 9557753), 3209 (r = 934938838313), 3217 (r = 4163542550985749), 3251 (r = 726692132140200599897), 3257 (r = 860772989), 3323 (r = 454651783349), 3329 (r = 14088029267286578870123057), 3433 (r = 250173846653), 3571 (r = 553747829).
-- (178 of 186 primes in all; residues, divisibilities and coprimality re-checked by kernel arithmetic.)
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is the one divisible by 5 and the cofactor is
-- 1 mod 3, so this argument needs a genuine factor = 2 mod 3; the q with none known remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of R divides a (3: 2297, 2657, 3361).
--   H2: some prime q = 3 mod 8 of R divides a (5: 443, 1723, 1979, 2267, 2659).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

/-- A prime q = 1 mod 8 of R divides a. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 3600 → q ∉ ([431, 439, 443, 457, 479, 521, 541, 547, 557, 563, 587, 593, 607, 613, 643, 653, 661, 683, 701, 757, 761, 797, 821, 823, 829, 853, 857, 863, 877, 883, 907, 911, 947, 953, 977, 983, 991, 1009, 1061, 1069, 1087, 1091, 1151, 1153, 1193, 1201, 1229, 1259, 1277, 1279, 1283, 1291, 1307, 1319, 1321, 1367, 1373, 1381, 1423, 1433, 1439, 1447, 1451, 1459, 1471, 1483, 1499, 1511, 1523, 1531, 1549, 1553, 1559, 1571, 1583, 1609, 1613, 1637, 1669, 1723, 1733, 1741, 1759, 1787, 1801, 1831, 1867, 1871, 1877, 1901, 1907, 1913, 1979, 2003, 2017, 2053, 2063, 2087, 2089, 2111, 2113, 2129, 2141, 2153, 2203, 2243, 2267, 2273, 2281, 2287, 2297, 2333, 2341, 2351, 2357, 2377, 2381, 2389, 2399, 2423, 2437, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2579, 2591, 2593, 2633, 2647, 2657, 2659, 2663, 2689, 2693, 2729, 2749, 2753, 2789, 2797, 2819, 2837, 2843, 2851, 2897, 2909, 2927, 2971, 2999, 3011, 3019, 3023, 3041, 3049, 3061, 3067, 3083, 3089, 3121, 3169, 3181, 3191, 3203, 3209, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3329, 3343, 3361, 3373, 3389, 3413, 3433, 3463, 3511, 3533, 3557, 3571] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([2297, 2657, 3361] : List ℕ), q ∣ padicValNat 2 n) →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ d, d ∣ padicValNat 2 n → Odd d → d%8=1 ∨ d%8=3) →
    (∀ q, q.Prime → q≠5 → q∣2^padicValNat 2 n+1 → q%3=1) →
    (19 ∣ n ∧ ∑ p ∈ (((n.primeFactors.erase 2).filter (fun r => r ≠ 5)).erase 19).erase 79, (p+1).factorization 5 = 1) →
    ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q ≤ B

/-- A prime q = 3 mod 8 of R divides a. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 →
    128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 3600 → q ∉ ([431, 439, 443, 457, 479, 521, 541, 547, 557, 563, 587, 593, 607, 613, 643, 653, 661, 683, 701, 757, 761, 797, 821, 823, 829, 853, 857, 863, 877, 883, 907, 911, 947, 953, 977, 983, 991, 1009, 1061, 1069, 1087, 1091, 1151, 1153, 1193, 1201, 1229, 1259, 1277, 1279, 1283, 1291, 1307, 1319, 1321, 1367, 1373, 1381, 1423, 1433, 1439, 1447, 1451, 1459, 1471, 1483, 1499, 1511, 1523, 1531, 1549, 1553, 1559, 1571, 1583, 1609, 1613, 1637, 1669, 1723, 1733, 1741, 1759, 1787, 1801, 1831, 1867, 1871, 1877, 1901, 1907, 1913, 1979, 2003, 2017, 2053, 2063, 2087, 2089, 2111, 2113, 2129, 2141, 2153, 2203, 2243, 2267, 2273, 2281, 2287, 2297, 2333, 2341, 2351, 2357, 2377, 2381, 2389, 2399, 2423, 2437, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2579, 2591, 2593, 2633, 2647, 2657, 2659, 2663, 2689, 2693, 2729, 2749, 2753, 2789, 2797, 2819, 2837, 2843, 2851, 2897, 2909, 2927, 2971, 2999, 3011, 3019, 3023, 3041, 3049, 3061, 3067, 3083, 3089, 3121, 3169, 3181, 3191, 3203, 3209, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3329, 3343, 3361, 3373, 3389, 3413, 3433, 3463, 3511, 3533, 3557, 3571] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([443, 1723, 1979, 2267, 2659] : List ℕ), q ∣ padicValNat 2 n) →
    ¬ 5 ∣ padicValNat 2 n →
    ¬ 27 ∣ padicValNat 2 n →
    (∀ d, d ∣ padicValNat 2 n → Odd d → d%8=1 ∨ d%8=3) →
    (∀ q, q.Prime → q≠5 → q∣2^padicValNat 2 n+1 → q%3=1) →
    (19 ∣ n ∧ ∑ p ∈ (((n.primeFactors.erase 2).filter (fun r => r ≠ 5)).erase 19).erase 79, (p+1).factorization 5 = 1) →
    ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q ≤ B

/-- Two coprime odd divisors of 2^(2q) + 1 | 2^m + 1 that are 2 mod 3 and prime to 5 give two suppliers of 3. -/
theorem two_sup {m q X Y : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hD : 2 ^ (2 * q) + 1 ∣ 2 ^ m + 1) (hX : (2 ^ (2 * q) + 1) % X = 0) (hY : (2 ^ (2 * q) + 1) % Y = 0)
    (hX3 : X % 3 = 2) (hY3 : Y % 3 = 2) (hX2 : X % 2 = 1) (hY2 : Y % 2 = 1)
    (hX5 : X % 5 ≠ 0) (hY5 : Y % 5 ≠ 0) (hc : Nat.gcd X Y = 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (hK5 4) E
  have hXm : X ∣ 2 ^ m + 1 := (Nat.dvd_of_mod_eq_zero hX).trans hD
  have hYm : Y ∣ 2 ^ m + 1 := (Nat.dvd_of_mod_eq_zero hY).trans hD
  obtain ⟨p, hp, hpX, hp3⟩ := exists_prime_mod3 X hX3
  obtain ⟨p', hp', hpY, hp'3⟩ := exists_prime_mod3 Y hY3
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hp'2 : p' ≠ 2 := by
    rintro rfl
    omega
  have hp5 : p ∉ ({5} : Finset ℕ) := by
    intro h5
    rw [Finset.mem_singleton] at h5
    subst h5
    omega
  have hp'5 : p' ∉ ({5} : Finset ℕ) := by
    intro h5
    rw [Finset.mem_singleton] at h5
    subst h5
    omega
  have gp := S2 p hp hp2 hp5 (hpX.trans hXm)
  have gp' := S2 p' hp' hp'2 hp'5 (hpY.trans hYm)
  have heq := S3 3 Nat.prime_three (by norm_num) (by decide) p gp p' gp' (by omega) (by omega)
  subst heq
  have h1 : p ∣ Nat.gcd X Y := Nat.dvd_gcd hpX hpY
  rw [hc] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([431, 439, 457, 479, 521, 541, 547, 557, 563, 587, 593, 607, 613, 643, 653, 661, 683, 701, 757, 761] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 431) (X := 2 ^ 431 - 2 ^ 216 + 1) (Y := (2 ^ 431 + 2 ^ 216 + 1) / 5) (hD 431 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 439) (X := 2 ^ 439 - 2 ^ 220 + 1) (Y := (2 ^ 439 + 2 ^ 220 + 1) / 5) (hD 439 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 457) (X := 6196333979234679466021864314534473) (Y := (2 ^ (2 * 457) + 1) / (5 * 6196333979234679466021864314534473)) (hD 457 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 479) (X := 2 ^ 479 - 2 ^ 240 + 1) (Y := (2 ^ 479 + 2 ^ 240 + 1) / 5) (hD 479 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 521) (X := 16673) (Y := (2 ^ (2 * 521) + 1) / (5 * 16673)) (hD 521 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 541) (X := 2 ^ 541 + 2 ^ 271 + 1) (Y := (2 ^ 541 - 2 ^ 271 + 1) / 5) (hD 541 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 547) (X := 67887077) (Y := (2 ^ (2 * 547) + 1) / (5 * 67887077)) (hD 547 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 557) (X := 2 ^ 557 + 2 ^ 279 + 1) (Y := (2 ^ 557 - 2 ^ 279 + 1) / 5) (hD 557 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 563) (X := 51797) (Y := (2 ^ (2 * 563) + 1) / (5 * 51797)) (hD 563 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 587) (X := 2434616217281) (Y := (2 ^ (2 * 587) + 1) / (5 * 2434616217281)) (hD 587 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 593) (X := 23360190343863455255753897) (Y := (2 ^ (2 * 593) + 1) / (5 * 23360190343863455255753897)) (hD 593 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 607) (X := 2 ^ 607 - 2 ^ 304 + 1) (Y := (2 ^ 607 + 2 ^ 304 + 1) / 5) (hD 607 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 613) (X := 2 ^ 613 + 2 ^ 307 + 1) (Y := (2 ^ 613 - 2 ^ 307 + 1) / 5) (hD 613 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 643) (X := 5926025872693688636842717229) (Y := (2 ^ (2 * 643) + 1) / (5 * 5926025872693688636842717229)) (hD 643 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 653) (X := 2 ^ 653 + 2 ^ 327 + 1) (Y := (2 ^ 653 - 2 ^ 327 + 1) / 5) (hD 653 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 661) (X := 2 ^ 661 + 2 ^ 331 + 1) (Y := (2 ^ 661 - 2 ^ 331 + 1) / 5) (hD 661 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 683) (X := 4247404264818657138999305956174050798533446150193040233) (Y := (2 ^ (2 * 683) + 1) / (5 * 4247404264818657138999305956174050798533446150193040233)) (hD 683 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 701) (X := 2 ^ 701 + 2 ^ 351 + 1) (Y := (2 ^ 701 - 2 ^ 351 + 1) / 5) (hD 701 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 757) (X := 2 ^ 757 + 2 ^ 379 + 1) (Y := (2 ^ 757 - 2 ^ 379 + 1) / 5) (hD 757 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 761) (X := 1567661) (Y := (2 ^ (2 * 761) + 1) / (5 * 1567661)) (hD 761 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([797, 821, 823, 829, 853, 857, 863, 877, 883, 907, 911, 947, 953, 977, 983, 991, 1009, 1061, 1069, 1087] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 797) (X := 2 ^ 797 + 2 ^ 399 + 1) (Y := (2 ^ 797 - 2 ^ 399 + 1) / 5) (hD 797 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 821) (X := 2 ^ 821 + 2 ^ 411 + 1) (Y := (2 ^ 821 - 2 ^ 411 + 1) / 5) (hD 821 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 823) (X := 2 ^ 823 - 2 ^ 412 + 1) (Y := (2 ^ 823 + 2 ^ 412 + 1) / 5) (hD 823 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 829) (X := 2 ^ 829 + 2 ^ 415 + 1) (Y := (2 ^ 829 - 2 ^ 415 + 1) / 5) (hD 829 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 853) (X := 2 ^ 853 + 2 ^ 427 + 1) (Y := (2 ^ 853 - 2 ^ 427 + 1) / 5) (hD 853 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 857) (X := 6871169125116761) (Y := (2 ^ (2 * 857) + 1) / (5 * 6871169125116761)) (hD 857 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 863) (X := 2 ^ 863 - 2 ^ 432 + 1) (Y := (2 ^ 863 + 2 ^ 432 + 1) / 5) (hD 863 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 877) (X := 2 ^ 877 + 2 ^ 439 + 1) (Y := (2 ^ 877 - 2 ^ 439 + 1) / 5) (hD 877 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 883) (X := 3533) (Y := (2 ^ (2 * 883) + 1) / (5 * 3533)) (hD 883 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 907) (X := 267301538121080056247956934369) (Y := (2 ^ (2 * 907) + 1) / (5 * 267301538121080056247956934369)) (hD 907 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 911) (X := 2 ^ 911 - 2 ^ 456 + 1) (Y := (2 ^ 911 + 2 ^ 456 + 1) / 5) (hD 911 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 947) (X := 189401) (Y := (2 ^ (2 * 947) + 1) / (5 * 189401)) (hD 947 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 953) (X := 2809306768001) (Y := (2 ^ (2 * 953) + 1) / (5 * 2809306768001)) (hD 953 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 977) (X := 415313933724293297909) (Y := (2 ^ (2 * 977) + 1) / (5 * 415313933724293297909)) (hD 977 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 983) (X := 2 ^ 983 - 2 ^ 492 + 1) (Y := (2 ^ 983 + 2 ^ 492 + 1) / 5) (hD 983 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 991) (X := 2 ^ 991 - 2 ^ 496 + 1) (Y := (2 ^ 991 + 2 ^ 496 + 1) / 5) (hD 991 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1009) (X := 1291942943772106529500099325194662891337468227487983754043873) (Y := (2 ^ (2 * 1009) + 1) / (5 * 1291942943772106529500099325194662891337468227487983754043873)) (hD 1009 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1061) (X := 2 ^ 1061 + 2 ^ 531 + 1) (Y := (2 ^ 1061 - 2 ^ 531 + 1) / 5) (hD 1061 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1069) (X := 2 ^ 1069 + 2 ^ 535 + 1) (Y := (2 ^ 1069 - 2 ^ 535 + 1) / 5) (hD 1069 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1087) (X := 2 ^ 1087 - 2 ^ 544 + 1) (Y := (2 ^ 1087 + 2 ^ 544 + 1) / 5) (hD 1087 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([1091, 1151, 1153, 1193, 1201, 1229, 1259, 1277, 1279, 1283, 1291, 1307, 1319, 1321, 1367, 1373, 1381, 1423, 1433, 1439] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 1091) (X := 2070456161) (Y := (2 ^ (2 * 1091) + 1) / (5 * 2070456161)) (hD 1091 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1151) (X := 2 ^ 1151 - 2 ^ 576 + 1) (Y := (2 ^ 1151 + 2 ^ 576 + 1) / 5) (hD 1151 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1153) (X := 109361035361) (Y := (2 ^ (2 * 1153) + 1) / (5 * 109361035361)) (hD 1153 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1193) (X := 55665356141) (Y := (2 ^ (2 * 1193) + 1) / (5 * 55665356141)) (hD 1193 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1201) (X := 2786321) (Y := (2 ^ (2 * 1201) + 1) / (5 * 2786321)) (hD 1201 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1229) (X := 2 ^ 1229 + 2 ^ 615 + 1) (Y := (2 ^ 1229 - 2 ^ 615 + 1) / 5) (hD 1229 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1259) (X := 28277141) (Y := (2 ^ (2 * 1259) + 1) / (5 * 28277141)) (hD 1259 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1277) (X := 2 ^ 1277 + 2 ^ 639 + 1) (Y := (2 ^ 1277 - 2 ^ 639 + 1) / 5) (hD 1277 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1279) (X := 2 ^ 1279 - 2 ^ 640 + 1) (Y := (2 ^ 1279 + 2 ^ 640 + 1) / 5) (hD 1279 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1283) (X := 790966569629) (Y := (2 ^ (2 * 1283) + 1) / (5 * 790966569629)) (hD 1283 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1291) (X := 5024694586458429351986046167371826130316951956646312584533) (Y := (2 ^ (2 * 1291) + 1) / (5 * 5024694586458429351986046167371826130316951956646312584533)) (hD 1291 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1307) (X := 684869) (Y := (2 ^ (2 * 1307) + 1) / (5 * 684869)) (hD 1307 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1319) (X := 2 ^ 1319 - 2 ^ 660 + 1) (Y := (2 ^ 1319 + 2 ^ 660 + 1) / 5) (hD 1319 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1321) (X := 57179215517) (Y := (2 ^ (2 * 1321) + 1) / (5 * 57179215517)) (hD 1321 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1367) (X := 2 ^ 1367 - 2 ^ 684 + 1) (Y := (2 ^ 1367 + 2 ^ 684 + 1) / 5) (hD 1367 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1373) (X := 2 ^ 1373 + 2 ^ 687 + 1) (Y := (2 ^ 1373 - 2 ^ 687 + 1) / 5) (hD 1373 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1381) (X := 2 ^ 1381 + 2 ^ 691 + 1) (Y := (2 ^ 1381 - 2 ^ 691 + 1) / 5) (hD 1381 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1423) (X := 2 ^ 1423 - 2 ^ 712 + 1) (Y := (2 ^ 1423 + 2 ^ 712 + 1) / 5) (hD 1423 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1433) (X := 44461655778705001209464244077) (Y := (2 ^ (2 * 1433) + 1) / (5 * 44461655778705001209464244077)) (hD 1433 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1439) (X := 2 ^ 1439 - 2 ^ 720 + 1) (Y := (2 ^ 1439 + 2 ^ 720 + 1) / 5) (hD 1439 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([1447, 1451, 1459, 1471, 1483, 1499, 1511, 1523, 1531, 1549, 1553, 1559, 1571, 1583, 1609, 1613, 1637, 1669, 1733, 1741] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 1447) (X := 2 ^ 1447 - 2 ^ 724 + 1) (Y := (2 ^ 1447 + 2 ^ 724 + 1) / 5) (hD 1447 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1451) (X := 133493) (Y := (2 ^ (2 * 1451) + 1) / (5 * 133493)) (hD 1451 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1459) (X := 30277164043193) (Y := (2 ^ (2 * 1459) + 1) / (5 * 30277164043193)) (hD 1459 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1471) (X := 2 ^ 1471 - 2 ^ 736 + 1) (Y := (2 ^ 1471 + 2 ^ 736 + 1) / 5) (hD 1471 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1483) (X := 88843448429056637) (Y := (2 ^ (2 * 1483) + 1) / (5 * 88843448429056637)) (hD 1483 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1499) (X := 36123396542237915182866917) (Y := (2 ^ (2 * 1499) + 1) / (5 * 36123396542237915182866917)) (hD 1499 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1511) (X := 2 ^ 1511 - 2 ^ 756 + 1) (Y := (2 ^ 1511 + 2 ^ 756 + 1) / 5) (hD 1511 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1523) (X := 108020109149) (Y := (2 ^ (2 * 1523) + 1) / (5 * 108020109149)) (hD 1523 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1531) (X := 108970457) (Y := (2 ^ (2 * 1531) + 1) / (5 * 108970457)) (hD 1531 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1549) (X := 2 ^ 1549 + 2 ^ 775 + 1) (Y := (2 ^ 1549 - 2 ^ 775 + 1) / 5) (hD 1549 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1553) (X := 16733127737) (Y := (2 ^ (2 * 1553) + 1) / (5 * 16733127737)) (hD 1553 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1559) (X := 2 ^ 1559 - 2 ^ 780 + 1) (Y := (2 ^ 1559 + 2 ^ 780 + 1) / 5) (hD 1559 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1571) (X := 691241) (Y := (2 ^ (2 * 1571) + 1) / (5 * 691241)) (hD 1571 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1583) (X := 2 ^ 1583 - 2 ^ 792 + 1) (Y := (2 ^ 1583 + 2 ^ 792 + 1) / 5) (hD 1583 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1609) (X := 5702297) (Y := (2 ^ (2 * 1609) + 1) / (5 * 5702297)) (hD 1609 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1613) (X := 2 ^ 1613 + 2 ^ 807 + 1) (Y := (2 ^ 1613 - 2 ^ 807 + 1) / 5) (hD 1613 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1637) (X := 2 ^ 1637 + 2 ^ 819 + 1) (Y := (2 ^ 1637 - 2 ^ 819 + 1) / 5) (hD 1637 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1669) (X := 2 ^ 1669 + 2 ^ 835 + 1) (Y := (2 ^ 1669 - 2 ^ 835 + 1) / 5) (hD 1669 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1733) (X := 2 ^ 1733 + 2 ^ 867 + 1) (Y := (2 ^ 1733 - 2 ^ 867 + 1) / 5) (hD 1733 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1741) (X := 2 ^ 1741 + 2 ^ 871 + 1) (Y := (2 ^ 1741 - 2 ^ 871 + 1) / 5) (hD 1741 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([1759, 1787, 1801, 1831, 1867, 1871, 1877, 1901, 1907, 1913, 2003, 2017, 2053, 2063, 2087, 2089, 2111, 2113, 2129, 2141] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 1759) (X := 2 ^ 1759 - 2 ^ 880 + 1) (Y := (2 ^ 1759 + 2 ^ 880 + 1) / 5) (hD 1759 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1787) (X := 264375929) (Y := (2 ^ (2 * 1787) + 1) / (5 * 264375929)) (hD 1787 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1801) (X := 23233706849) (Y := (2 ^ (2 * 1801) + 1) / (5 * 23233706849)) (hD 1801 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1831) (X := 2 ^ 1831 - 2 ^ 916 + 1) (Y := (2 ^ 1831 + 2 ^ 916 + 1) / 5) (hD 1831 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1867) (X := 4382669950152869) (Y := (2 ^ (2 * 1867) + 1) / (5 * 4382669950152869)) (hD 1867 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1871) (X := 2 ^ 1871 - 2 ^ 936 + 1) (Y := (2 ^ 1871 + 2 ^ 936 + 1) / 5) (hD 1871 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1877) (X := 2 ^ 1877 + 2 ^ 939 + 1) (Y := (2 ^ 1877 - 2 ^ 939 + 1) / 5) (hD 1877 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1901) (X := 2 ^ 1901 + 2 ^ 951 + 1) (Y := (2 ^ 1901 - 2 ^ 951 + 1) / 5) (hD 1901 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1907) (X := 948679334770882116578007929) (Y := (2 ^ (2 * 1907) + 1) / (5 * 948679334770882116578007929)) (hD 1907 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 1913) (X := 1591150987961) (Y := (2 ^ (2 * 1913) + 1) / (5 * 1591150987961)) (hD 1913 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2003) (X := 250739578049) (Y := (2 ^ (2 * 2003) + 1) / (5 * 250739578049)) (hD 2003 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2017) (X := 8069) (Y := (2 ^ (2 * 2017) + 1) / (5 * 8069)) (hD 2017 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2053) (X := 2 ^ 2053 + 2 ^ 1027 + 1) (Y := (2 ^ 2053 - 2 ^ 1027 + 1) / 5) (hD 2053 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2063) (X := 2 ^ 2063 - 2 ^ 1032 + 1) (Y := (2 ^ 2063 + 2 ^ 1032 + 1) / 5) (hD 2063 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2087) (X := 2 ^ 2087 - 2 ^ 1044 + 1) (Y := (2 ^ 2087 + 2 ^ 1044 + 1) / 5) (hD 2087 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2089) (X := 83561) (Y := (2 ^ (2 * 2089) + 1) / (5 * 83561)) (hD 2089 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2111) (X := 2 ^ 2111 - 2 ^ 1056 + 1) (Y := (2 ^ 2111 + 2 ^ 1056 + 1) / 5) (hD 2111 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2113) (X := 1216494706859915129) (Y := (2 ^ (2 * 2113) + 1) / (5 * 1216494706859915129)) (hD 2113 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2129) (X := 451991976928000319496195197770521473) (Y := (2 ^ (2 * 2129) + 1) / (5 * 451991976928000319496195197770521473)) (hD 2129 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2141) (X := 2 ^ 2141 + 2 ^ 1071 + 1) (Y := (2 ^ 2141 - 2 ^ 1071 + 1) / 5) (hD 2141 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([2153, 2203, 2243, 2273, 2281, 2287, 2333, 2341, 2351, 2357, 2377, 2381, 2389, 2399, 2423, 2437, 2473, 2477, 2503, 2521] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 2153) (X := 272492464241) (Y := (2 ^ (2 * 2153) + 1) / (5 * 272492464241)) (hD 2153 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2203) (X := 379808347181) (Y := (2 ^ (2 * 2203) + 1) / (5 * 379808347181)) (hD 2203 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2243) (X := 71777) (Y := (2 ^ (2 * 2243) + 1) / (5 * 71777)) (hD 2243 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2273) (X := 2970352275668777) (Y := (2 ^ (2 * 2273) + 1) / (5 * 2970352275668777)) (hD 2273 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2281) (X := 26271537357151066722738558929) (Y := (2 ^ (2 * 2281) + 1) / (5 * 26271537357151066722738558929)) (hD 2281 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2287) (X := 2 ^ 2287 - 2 ^ 1144 + 1) (Y := (2 ^ 2287 + 2 ^ 1144 + 1) / 5) (hD 2287 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2333) (X := 2 ^ 2333 + 2 ^ 1167 + 1) (Y := (2 ^ 2333 - 2 ^ 1167 + 1) / 5) (hD 2333 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2341) (X := 2 ^ 2341 + 2 ^ 1171 + 1) (Y := (2 ^ 2341 - 2 ^ 1171 + 1) / 5) (hD 2341 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2351) (X := 2 ^ 2351 - 2 ^ 1176 + 1) (Y := (2 ^ 2351 + 2 ^ 1176 + 1) / 5) (hD 2351 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2357) (X := 2 ^ 2357 + 2 ^ 1179 + 1) (Y := (2 ^ 2357 - 2 ^ 1179 + 1) / 5) (hD 2357 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2377) (X := 237701) (Y := (2 ^ (2 * 2377) + 1) / (5 * 237701)) (hD 2377 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2381) (X := 2 ^ 2381 + 2 ^ 1191 + 1) (Y := (2 ^ 2381 - 2 ^ 1191 + 1) / 5) (hD 2381 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2389) (X := 2 ^ 2389 + 2 ^ 1195 + 1) (Y := (2 ^ 2389 - 2 ^ 1195 + 1) / 5) (hD 2389 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2399) (X := 2 ^ 2399 - 2 ^ 1200 + 1) (Y := (2 ^ 2399 + 2 ^ 1200 + 1) / 5) (hD 2399 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2423) (X := 2 ^ 2423 - 2 ^ 1212 + 1) (Y := (2 ^ 2423 + 2 ^ 1212 + 1) / 5) (hD 2423 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2437) (X := 2 ^ 2437 + 2 ^ 1219 + 1) (Y := (2 ^ 2437 - 2 ^ 1219 + 1) / 5) (hD 2437 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2473) (X := 30018999965790886153076440284533) (Y := (2 ^ (2 * 2473) + 1) / (5 * 30018999965790886153076440284533)) (hD 2473 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2477) (X := 2 ^ 2477 + 2 ^ 1239 + 1) (Y := (2 ^ 2477 - 2 ^ 1239 + 1) / 5) (hD 2477 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2503) (X := 2 ^ 2503 - 2 ^ 1252 + 1) (Y := (2 ^ 2503 + 2 ^ 1252 + 1) / 5) (hD 2503 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2521) (X := 61260733613) (Y := (2 ^ (2 * 2521) + 1) / (5 * 61260733613)) (hD 2521 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([2543, 2551, 2557, 2579, 2591, 2593, 2633, 2647, 2663, 2689, 2693, 2729, 2749, 2753, 2789, 2797, 2819, 2837, 2843, 2851] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 2543) (X := 2 ^ 2543 - 2 ^ 1272 + 1) (Y := (2 ^ 2543 + 2 ^ 1272 + 1) / 5) (hD 2543 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2551) (X := 2 ^ 2551 - 2 ^ 1276 + 1) (Y := (2 ^ 2551 + 2 ^ 1276 + 1) / 5) (hD 2551 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2557) (X := 2 ^ 2557 + 2 ^ 1279 + 1) (Y := (2 ^ 2557 - 2 ^ 1279 + 1) / 5) (hD 2557 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2579) (X := 1482128893649) (Y := (2 ^ (2 * 2579) + 1) / (5 * 1482128893649)) (hD 2579 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2591) (X := 2 ^ 2591 - 2 ^ 1296 + 1) (Y := (2 ^ 2591 + 2 ^ 1296 + 1) / 5) (hD 2591 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2593) (X := 19115597) (Y := (2 ^ (2 * 2593) + 1) / (5 * 19115597)) (hD 2593 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2633) (X := 32059409) (Y := (2 ^ (2 * 2633) + 1) / (5 * 32059409)) (hD 2633 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2647) (X := 2 ^ 2647 - 2 ^ 1324 + 1) (Y := (2 ^ 2647 + 2 ^ 1324 + 1) / 5) (hD 2647 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2663) (X := 2 ^ 2663 - 2 ^ 1332 + 1) (Y := (2 ^ 2663 + 2 ^ 1332 + 1) / 5) (hD 2663 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2689) (X := 8218347677) (Y := (2 ^ (2 * 2689) + 1) / (5 * 8218347677)) (hD 2689 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2693) (X := 2 ^ 2693 + 2 ^ 1347 + 1) (Y := (2 ^ 2693 - 2 ^ 1347 + 1) / 5) (hD 2693 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2729) (X := 54581) (Y := (2 ^ (2 * 2729) + 1) / (5 * 54581)) (hD 2729 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2749) (X := 2 ^ 2749 + 2 ^ 1375 + 1) (Y := (2 ^ 2749 - 2 ^ 1375 + 1) / 5) (hD 2749 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2753) (X := 5629070695637) (Y := (2 ^ (2 * 2753) + 1) / (5 * 5629070695637)) (hD 2753 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2789) (X := 2 ^ 2789 + 2 ^ 1395 + 1) (Y := (2 ^ 2789 - 2 ^ 1395 + 1) / 5) (hD 2789 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2797) (X := 2 ^ 2797 + 2 ^ 1399 + 1) (Y := (2 ^ 2797 - 2 ^ 1399 + 1) / 5) (hD 2797 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2819) (X := 293177) (Y := (2 ^ (2 * 2819) + 1) / (5 * 293177)) (hD 2819 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2837) (X := 2 ^ 2837 + 2 ^ 1419 + 1) (Y := (2 ^ 2837 - 2 ^ 1419 + 1) / 5) (hD 2837 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2843) (X := 45021749) (Y := (2 ^ (2 * 2843) + 1) / (5 * 45021749)) (hD 2843 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2851) (X := 250889) (Y := (2 ^ (2 * 2851) + 1) / (5 * 250889)) (hD 2851 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([2897, 2909, 2927, 2971, 2999, 3011, 3019, 3023, 3041, 3049, 3061, 3067, 3083, 3089, 3121, 3169, 3181, 3191, 3203, 3209] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 2897) (X := 2204128525673029019500650719633) (Y := (2 ^ (2 * 2897) + 1) / (5 * 2204128525673029019500650719633)) (hD 2897 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2909) (X := 2 ^ 2909 + 2 ^ 1455 + 1) (Y := (2 ^ 2909 - 2 ^ 1455 + 1) / 5) (hD 2909 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2927) (X := 2 ^ 2927 - 2 ^ 1464 + 1) (Y := (2 ^ 2927 + 2 ^ 1464 + 1) / 5) (hD 2927 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2971) (X := 125579422939736807686037) (Y := (2 ^ (2 * 2971) + 1) / (5 * 125579422939736807686037)) (hD 2971 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 2999) (X := 2 ^ 2999 - 2 ^ 1500 + 1) (Y := (2 ^ 2999 + 2 ^ 1500 + 1) / 5) (hD 2999 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3011) (X := 1838247862229) (Y := (2 ^ (2 * 3011) + 1) / (5 * 1838247862229)) (hD 3011 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3019) (X := 3034173155873) (Y := (2 ^ (2 * 3019) + 1) / (5 * 3034173155873)) (hD 3019 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3023) (X := 2 ^ 3023 - 2 ^ 1512 + 1) (Y := (2 ^ 3023 + 2 ^ 1512 + 1) / 5) (hD 3023 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3041) (X := 27355152184604175317) (Y := (2 ^ (2 * 3041) + 1) / (5 * 27355152184604175317)) (hD 3041 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3049) (X := 12197) (Y := (2 ^ (2 * 3049) + 1) / (5 * 12197)) (hD 3049 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3061) (X := 2 ^ 3061 + 2 ^ 1531 + 1) (Y := (2 ^ 3061 - 2 ^ 1531 + 1) / 5) (hD 3061 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3067) (X := 12269) (Y := (2 ^ (2 * 3067) + 1) / (5 * 12269)) (hD 3067 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3083) (X := 39825936273533) (Y := (2 ^ (2 * 3083) + 1) / (5 * 39825936273533)) (hD 3083 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3089) (X := 27180876491110995953021) (Y := (2 ^ (2 * 3089) + 1) / (5 * 27180876491110995953021)) (hD 3089 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3121) (X := 162293) (Y := (2 ^ (2 * 3121) + 1) / (5 * 162293)) (hD 3121 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3169) (X := 126761) (Y := (2 ^ (2 * 3169) + 1) / (5 * 126761)) (hD 3169 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3181) (X := 2 ^ 3181 + 2 ^ 1591 + 1) (Y := (2 ^ 3181 - 2 ^ 1591 + 1) / 5) (hD 3181 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3191) (X := 2 ^ 3191 - 2 ^ 1596 + 1) (Y := (2 ^ 3191 + 2 ^ 1596 + 1) / 5) (hD 3191 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3203) (X := 9557753) (Y := (2 ^ (2 * 3203) + 1) / (5 * 9557753)) (hD 3203 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3209) (X := 934938838313) (Y := (2 ^ (2 * 3209) + 1) / (5 * 934938838313)) (hD 3209 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([3217, 3251, 3253, 3257, 3271, 3301, 3323, 3329, 3343, 3373, 3389, 3413, 3433, 3463, 3511, 3533, 3557, 3571] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 3217) (X := 4163542550985749) (Y := (2 ^ (2 * 3217) + 1) / (5 * 4163542550985749)) (hD 3217 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3251) (X := 726692132140200599897) (Y := (2 ^ (2 * 3251) + 1) / (5 * 726692132140200599897)) (hD 3251 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3253) (X := 2 ^ 3253 + 2 ^ 1627 + 1) (Y := (2 ^ 3253 - 2 ^ 1627 + 1) / 5) (hD 3253 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3257) (X := 860772989) (Y := (2 ^ (2 * 3257) + 1) / (5 * 860772989)) (hD 3257 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3271) (X := 2 ^ 3271 - 2 ^ 1636 + 1) (Y := (2 ^ 3271 + 2 ^ 1636 + 1) / 5) (hD 3271 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3301) (X := 2 ^ 3301 + 2 ^ 1651 + 1) (Y := (2 ^ 3301 - 2 ^ 1651 + 1) / 5) (hD 3301 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3323) (X := 454651783349) (Y := (2 ^ (2 * 3323) + 1) / (5 * 454651783349)) (hD 3323 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3329) (X := 14088029267286578870123057) (Y := (2 ^ (2 * 3329) + 1) / (5 * 14088029267286578870123057)) (hD 3329 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3343) (X := 2 ^ 3343 - 2 ^ 1672 + 1) (Y := (2 ^ 3343 + 2 ^ 1672 + 1) / 5) (hD 3343 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3373) (X := 2 ^ 3373 + 2 ^ 1687 + 1) (Y := (2 ^ 3373 - 2 ^ 1687 + 1) / 5) (hD 3373 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3389) (X := 2 ^ 3389 + 2 ^ 1695 + 1) (Y := (2 ^ 3389 - 2 ^ 1695 + 1) / 5) (hD 3389 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3413) (X := 2 ^ 3413 + 2 ^ 1707 + 1) (Y := (2 ^ 3413 - 2 ^ 1707 + 1) / 5) (hD 3413 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3433) (X := 250173846653) (Y := (2 ^ (2 * 3433) + 1) / (5 * 250173846653)) (hD 3433 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3463) (X := 2 ^ 3463 - 2 ^ 1732 + 1) (Y := (2 ^ 3463 + 2 ^ 1732 + 1) / 5) (hD 3463 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3511) (X := 2 ^ 3511 - 2 ^ 1756 + 1) (Y := (2 ^ 3511 + 2 ^ 1756 + 1) / 5) (hD 3511 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3533) (X := 2 ^ 3533 + 2 ^ 1767 + 1) (Y := (2 ^ 3533 - 2 ^ 1767 + 1) / 5) (hD 3533 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3557) (X := 2 ^ 3557 + 2 ^ 1779 + 1) (Y := (2 ^ 3557 - 2 ^ 1779 + 1) / 5) (hD 3557 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 3571) (X := 553747829) (Y := (2 ^ (2 * 3571) + 1) / (5 * 553747829)) (hD 3571 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem cover : ∀ q ∈ ([431, 439, 443, 457, 479, 521, 541, 547, 557, 563, 587, 593, 607, 613, 643, 653, 661, 683, 701, 757, 761, 797, 821, 823, 829, 853, 857, 863, 877, 883, 907, 911, 947, 953, 977, 983, 991, 1009, 1061, 1069, 1087, 1091, 1151, 1153, 1193, 1201, 1229, 1259, 1277, 1279, 1283, 1291, 1307, 1319, 1321, 1367, 1373, 1381, 1423, 1433, 1439, 1447, 1451, 1459, 1471, 1483, 1499, 1511, 1523, 1531, 1549, 1553, 1559, 1571, 1583, 1609, 1613, 1637, 1669, 1723, 1733, 1741, 1759, 1787, 1801, 1831, 1867, 1871, 1877, 1901, 1907, 1913, 1979, 2003, 2017, 2053, 2063, 2087, 2089, 2111, 2113, 2129, 2141, 2153, 2203, 2243, 2267, 2273, 2281, 2287, 2297, 2333, 2341, 2351, 2357, 2377, 2381, 2389, 2399, 2423, 2437, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2579, 2591, 2593, 2633, 2647, 2657, 2659, 2663, 2689, 2693, 2729, 2749, 2753, 2789, 2797, 2819, 2837, 2843, 2851, 2897, 2909, 2927, 2971, 2999, 3011, 3019, 3023, 3041, 3049, 3061, 3067, 3083, 3089, 3121, 3169, 3181, 3191, 3203, 3209, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3329, 3343, 3361, 3373, 3389, 3413, 3433, 3463, 3511, 3533, 3557, 3571] : List ℕ), q ∈ ([2297, 2657, 3361] : List ℕ) ∨ q ∈ ([443, 1723, 1979, 2267, 2659] : List ℕ) ∨ q ∈ ([431, 439, 457, 479, 521, 541, 547, 557, 563, 587, 593, 607, 613, 643, 653, 661, 683, 701, 757, 761] : List ℕ) ∨ q ∈ ([797, 821, 823, 829, 853, 857, 863, 877, 883, 907, 911, 947, 953, 977, 983, 991, 1009, 1061, 1069, 1087] : List ℕ) ∨ q ∈ ([1091, 1151, 1153, 1193, 1201, 1229, 1259, 1277, 1279, 1283, 1291, 1307, 1319, 1321, 1367, 1373, 1381, 1423, 1433, 1439] : List ℕ) ∨ q ∈ ([1447, 1451, 1459, 1471, 1483, 1499, 1511, 1523, 1531, 1549, 1553, 1559, 1571, 1583, 1609, 1613, 1637, 1669, 1733, 1741] : List ℕ) ∨ q ∈ ([1759, 1787, 1801, 1831, 1867, 1871, 1877, 1901, 1907, 1913, 2003, 2017, 2053, 2063, 2087, 2089, 2111, 2113, 2129, 2141] : List ℕ) ∨ q ∈ ([2153, 2203, 2243, 2273, 2281, 2287, 2333, 2341, 2351, 2357, 2377, 2381, 2389, 2399, 2423, 2437, 2473, 2477, 2503, 2521] : List ℕ) ∨ q ∈ ([2543, 2551, 2557, 2579, 2591, 2593, 2633, 2647, 2663, 2689, 2693, 2729, 2749, 2753, 2789, 2797, 2819, 2837, 2843, 2851] : List ℕ) ∨ q ∈ ([2897, 2909, 2927, 2971, 2999, 3011, 3019, 3023, 3041, 3049, 3061, 3067, 3083, 3089, 3121, 3169, 3181, 3191, 3203, 3209] : List ℕ) ∨ q ∈ ([3217, 3251, 3253, 3257, 3271, 3301, 3323, 3329, 3343, 3373, 3389, 3413, 3433, 3463, 3511, 3533, 3557, 3571] : List ℕ) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  rintro ⟨B1, g1⟩ ⟨B2, g2⟩
  refine ⟨B1 + B2, fun n h hiff he hpar x4 hK hy x7 x8 x9 x10 x11 => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  obtain ⟨q, hq, h7, hle, hd⟩ := hy
  have hR : q ∈ ([431, 439, 443, 457, 479, 521, 541, 547, 557, 563, 587, 593, 607, 613, 643, 653, 661, 683, 701, 757, 761, 797, 821, 823, 829, 853, 857, 863, 877, 883, 907, 911, 947, 953, 977, 983, 991, 1009, 1061, 1069, 1087, 1091, 1151, 1153, 1193, 1201, 1229, 1259, 1277, 1279, 1283, 1291, 1307, 1319, 1321, 1367, 1373, 1381, 1423, 1433, 1439, 1447, 1451, 1459, 1471, 1483, 1499, 1511, 1523, 1531, 1549, 1553, 1559, 1571, 1583, 1609, 1613, 1637, 1669, 1723, 1733, 1741, 1759, 1787, 1801, 1831, 1867, 1871, 1877, 1901, 1907, 1913, 1979, 2003, 2017, 2053, 2063, 2087, 2089, 2111, 2113, 2129, 2141, 2153, 2203, 2243, 2267, 2273, 2281, 2287, 2297, 2333, 2341, 2351, 2357, 2377, 2381, 2389, 2399, 2423, 2437, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2579, 2591, 2593, 2633, 2647, 2657, 2659, 2663, 2689, 2693, 2729, 2749, 2753, 2789, 2797, 2819, 2837, 2843, 2851, 2897, 2909, 2927, 2971, 2999, 3011, 3019, 3023, 3041, 3049, 3061, 3067, 3083, 3089, 3121, 3169, 3181, 3191, 3203, 3209, 3217, 3251, 3253, 3257, 3271, 3301, 3323, 3329, 3343, 3361, 3373, 3389, 3413, 3433, 3463, 3511, 3533, 3557, 3571] : List ℕ) := by
    by_contra hR
    exact hK q hq h7 hle hR hd
  rcases cover q hR with c1 | c2 | k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8
  · have := g1 n h hiff he hpar x4 hK ⟨q, c1, hd⟩ x7 x8 x9 x10 x11
    exact fun q' hq' hd' => le_trans (this q' hq' hd') (by omega)
  · have := g2 n h hiff he hpar x4 hK ⟨q, c2, hd⟩ x7 x8 x9 x10 x11
    exact fun q' hq' hd' => le_trans (this q' hq' hd') (by omega)
  · exact (ak_0 hP hzP E hpar q k0 hd).elim
  · exact (ak_1 hP hzP E hpar q k1 hd).elim
  · exact (ak_2 hP hzP E hpar q k2 hd).elim
  · exact (ak_3 hP hzP E hpar q k3 hd).elim
  · exact (ak_4 hP hzP E hpar q k4 hd).elim
  · exact (ak_5 hP hzP E hpar q k5 hd).elim
  · exact (ak_6 hP hzP E hpar q k6 hd).elim
  · exact (ak_7 hP hzP E hpar q k7 hd).elim
  · exact (ak_8 hP hzP E hpar q k8 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1
