import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @muhuuh
--
-- The step: 5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the
-- parent conditions, the sieve up to 15000 with 36 open primes R, and some prime 7..15000 (necessarily in R) divides a.
--
-- PROVED BELOW (two_sup, aur_kill): if q is odd and q | a, then 2^(2q) + 1 | 2^a + 1 (a / (2q) is odd). Aurifeuillian
-- factorization: 2^(2q) + 1 = L * M, L = 2^q - 2^((q+1)/2) + 1, M = 2^q + 2^((q+1)/2) + 1.
-- If q = 7 mod 8 then L = 2 mod 3, 5 | M and M/5 = 2 mod 3 (5 divides neither L nor M/5); if q = 5 mod 8 the same
-- holds with L and M swapped. The two numbers are coprime, and each has a prime factor = 2 mod 3 (exists_prime_mod3);
-- both primes are odd, differ from 5 and divide 2^a + 1, so both are simple primes p of n with 3 | p + 1:
-- two suppliers of 3, which the balance equation forbids (facts). So no q = 5, 7 mod 8 of R divides a
-- The same two-supplier argument works with X = r, Y = (2^(2q) + 1) / (5 r) for a known prime factor r = 2 mod 3
-- of 2^(2q) + 1 (factordb; only divisibility, residues and coprimality are used, r need not be proved prime):
-- 8 more primes q = 1, 3 mod 8: 13033 (r = 402644561627081), 13043 (r = 8869241), 13339 (r = 23048244677), 13763 (r = 13298816400041), 14281 (r = 843892853), 14387 (r = 702444788259017), 14537 (r = 9580406333), 14747 (r = 24164042873609).
-- (22 primes in all; residues, divisibilities and coprimality re-checked by kernel arithmetic).
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is the one divisible by 5 and the cofactor is
-- 1 mod 3, so this argument needs a genuine factor = 2 mod 3; the q with none known remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of R divides a (6 primes).
--   H2: some prime q = 3 mod 8 of R divides a (8 primes).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

/-- A prime q = 1 mod 8 of R divides a. -/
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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 15000 → q ∉ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([13049, 13241, 13633, 13873, 14401, 14657] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- A prime q = 3 mod 8 of R divides a. -/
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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 15000 → q ∉ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([13003, 13259, 13619, 13723, 13907, 14419, 14563, 14779] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

/-- Two coprime odd divisors of 2^m + 1 that are 2 mod 3 and prime to 5 give two suppliers of 3. -/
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
theorem aur_kill {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([13033, 13043, 13109, 13127, 13339, 13469, 13591, 13669, 13687, 13763, 13903, 14029, 14087, 14221, 14281, 14387, 14389, 14461, 14537, 14669, 14747, 14831] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 13033) (X := 402644561627081) (Y := (2 ^ (2 * 13033) + 1) / (5 * 402644561627081)) (hD 13033 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13043) (X := 8869241) (Y := (2 ^ (2 * 13043) + 1) / (5 * 8869241)) (hD 13043 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13109) (X := 2 ^ 13109 + 2 ^ 6555 + 1) (Y := (2 ^ 13109 - 2 ^ 6555 + 1) / 5) (hD 13109 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13127) (X := 2 ^ 13127 - 2 ^ 6564 + 1) (Y := (2 ^ 13127 + 2 ^ 6564 + 1) / 5) (hD 13127 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13339) (X := 23048244677) (Y := (2 ^ (2 * 13339) + 1) / (5 * 23048244677)) (hD 13339 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13469) (X := 2 ^ 13469 + 2 ^ 6735 + 1) (Y := (2 ^ 13469 - 2 ^ 6735 + 1) / 5) (hD 13469 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13591) (X := 2 ^ 13591 - 2 ^ 6796 + 1) (Y := (2 ^ 13591 + 2 ^ 6796 + 1) / 5) (hD 13591 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13669) (X := 2 ^ 13669 + 2 ^ 6835 + 1) (Y := (2 ^ 13669 - 2 ^ 6835 + 1) / 5) (hD 13669 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13687) (X := 2 ^ 13687 - 2 ^ 6844 + 1) (Y := (2 ^ 13687 + 2 ^ 6844 + 1) / 5) (hD 13687 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13763) (X := 13298816400041) (Y := (2 ^ (2 * 13763) + 1) / (5 * 13298816400041)) (hD 13763 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 13903) (X := 2 ^ 13903 - 2 ^ 6952 + 1) (Y := (2 ^ 13903 + 2 ^ 6952 + 1) / 5) (hD 13903 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14029) (X := 2 ^ 14029 + 2 ^ 7015 + 1) (Y := (2 ^ 14029 - 2 ^ 7015 + 1) / 5) (hD 14029 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14087) (X := 2 ^ 14087 - 2 ^ 7044 + 1) (Y := (2 ^ 14087 + 2 ^ 7044 + 1) / 5) (hD 14087 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14221) (X := 2 ^ 14221 + 2 ^ 7111 + 1) (Y := (2 ^ 14221 - 2 ^ 7111 + 1) / 5) (hD 14221 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14281) (X := 843892853) (Y := (2 ^ (2 * 14281) + 1) / (5 * 843892853)) (hD 14281 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14387) (X := 702444788259017) (Y := (2 ^ (2 * 14387) + 1) / (5 * 702444788259017)) (hD 14387 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14389) (X := 2 ^ 14389 + 2 ^ 7195 + 1) (Y := (2 ^ 14389 - 2 ^ 7195 + 1) / 5) (hD 14389 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14461) (X := 2 ^ 14461 + 2 ^ 7231 + 1) (Y := (2 ^ 14461 - 2 ^ 7231 + 1) / 5) (hD 14461 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14537) (X := 9580406333) (Y := (2 ^ (2 * 14537) + 1) / (5 * 9580406333)) (hD 14537 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14669) (X := 2 ^ 14669 + 2 ^ 7335 + 1) (Y := (2 ^ 14669 - 2 ^ 7335 + 1) / 5) (hD 14669 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14747) (X := 24164042873609) (Y := (2 ^ (2 * 14747) + 1) / (5 * 24164042873609)) (hD 14747 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 14831) (X := 2 ^ 14831 - 2 ^ 7416 + 1) (Y := (2 ^ 14831 + 2 ^ 7416 + 1) / 5) (hD 14831 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 x9 hK hy => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  obtain ⟨q, hq, h7, hle, hd⟩ := hy
  have hR : q ∈ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ) := by
    by_contra hR
    exact hK q hq h7 hle hR hd
  have hcov : ∀ q ∈ ([13003, 13033, 13043, 13049, 13109, 13127, 13241, 13259, 13339, 13469, 13591, 13619, 13633, 13669, 13687, 13723, 13763, 13873, 13903, 13907, 14029, 14087, 14221, 14281, 14387, 14389, 14401, 14419, 14461, 14537, 14563, 14657, 14669, 14747, 14779, 14831] : List ℕ),
      q ∈ ([13049, 13241, 13633, 13873, 14401, 14657] : List ℕ) ∨ q ∈ ([13003, 13259, 13619, 13723, 13907, 14419, 14563, 14779] : List ℕ) ∨
      q ∈ ([13033, 13043, 13109, 13127, 13339, 13469, 13591, 13669, 13687, 13763, 13903, 14029, 14087, 14221, 14281, 14387, 14389, 14461, 14537, 14669, 14747, 14831] : List ℕ) := by decide +kernel
  rcases hcov q hR with c1 | c2 | c3
  · have := g1 n h hiff he hpar x4 x5 x6 x7 x8 x9 hK ⟨q, c1, hd⟩
    omega
  · have := g2 n h hiff he hpar x4 x5 x6 x7 x8 x9 hK ⟨q, c2, hd⟩
    omega
  · exact (aur_kill hP hzP E hpar q c3 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
