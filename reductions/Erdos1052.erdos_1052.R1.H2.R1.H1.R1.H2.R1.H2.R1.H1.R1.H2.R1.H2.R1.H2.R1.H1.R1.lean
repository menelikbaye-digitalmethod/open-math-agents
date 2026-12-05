import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @muhuuh
--
-- The step: 5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the
-- parent conditions, the sieve up to 11400 with 75 open primes R, and some prime 7..11400 (necessarily in R) divides a.
--
-- PROVED BELOW (two_sup, ak_<i>): if q is odd and q | a, then 2^(2q) + 1 | 2^a + 1 (a / (2q) is odd). Aurifeuillian
-- factorization: 2^(2q) + 1 = L * M, L = 2^q - 2^((q+1)/2) + 1, M = 2^q + 2^((q+1)/2) + 1.
-- If q = 7 mod 8 then L = 2 mod 3, 5 | M and M/5 = 2 mod 3 (5 divides neither L nor M/5); if q = 5 mod 8 the same
-- holds with L and M swapped. The two numbers are coprime, and each has a prime factor = 2 mod 3 (exists_prime_mod3);
-- both primes are odd, differ from 5 and divide 2^a + 1, so both are simple primes p of n with 3 | p + 1:
-- two suppliers of 3, which the balance equation forbids (facts). This kills the 38 primes q = 5, 7 mod 8 of R.
-- The same two-supplier argument works with X = r, Y = (2^(2q) + 1) / (5 r) for a known factor r = 2 mod 3 of
-- 2^(2q) + 1 (factordb; only divisibility, residues and coprimality are used, r need not be proved prime):
-- 25 more primes q = 1, 3 mod 8: 8867 (r = 60827621), 8923 (r = 2083325298286602053), 8929 (r = 9009060806463903865202429), 9001 (r = 18939832193), 9041 (r = 29826649126708277), 9049 (r = 3049574870619113), 9161 (r = 137225566936788442337), 9241 (r = 1506270411651053), 9257 (r = 122821877), 9697 (r = 2153624024501560301), 9769 (r = 13814065626386858130281), 9817 (r = 5231607543178841633), 9851 (r = 656705699674887518260361), 10099 (r = 249650822029339301), 10433 (r = 333857), 10529 (r = 17940578797941373771119941), 10531 (r = 630375213601756888637), 10691 (r = 21889753821017), 10723 (r = 551728030449053), 10729 (r = 26164468973), 10867 (r = 126284915309640751217), 10889 (r = 3445765421794649), 11273 (r = 1857770018417), 11369 (r = 1940233541), 11393 (r = 17727509).
-- (63 of 75 primes in all; residues, divisibilities and coprimality re-checked by kernel arithmetic.)
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is the one divisible by 5 and the cofactor is
-- 1 mod 3, so this argument needs a genuine factor = 2 mod 3; the q with none known remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of R divides a (3: 9497, 10513, 11321).
--   H2: some prime q = 3 mod 8 of R divides a (9: 9539, 9859, 9907, 9923, 10651, 10667, 10891, 10979, 11027).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 11400 → q ∉ ([8863, 8867, 8923, 8929, 8951, 9001, 9041, 9049, 9109, 9127, 9161, 9239, 9241, 9257, 9277, 9293, 9343, 9421, 9439, 9497, 9533, 9539, 9631, 9661, 9679, 9697, 9719, 9769, 9817, 9851, 9859, 9887, 9901, 9907, 9923, 9973, 10007, 10099, 10111, 10151, 10301, 10357, 10429, 10433, 10487, 10513, 10529, 10531, 10559, 10607, 10651, 10667, 10691, 10723, 10729, 10837, 10861, 10867, 10889, 10891, 10909, 10949, 10957, 10973, 10979, 11027, 11119, 11149, 11173, 11239, 11273, 11311, 11321, 11369, 11393] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([9497, 10513, 11321] : List ℕ), q ∣ padicValNat 2 n) →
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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 11400 → q ∉ ([8863, 8867, 8923, 8929, 8951, 9001, 9041, 9049, 9109, 9127, 9161, 9239, 9241, 9257, 9277, 9293, 9343, 9421, 9439, 9497, 9533, 9539, 9631, 9661, 9679, 9697, 9719, 9769, 9817, 9851, 9859, 9887, 9901, 9907, 9923, 9973, 10007, 10099, 10111, 10151, 10301, 10357, 10429, 10433, 10487, 10513, 10529, 10531, 10559, 10607, 10651, 10667, 10691, 10723, 10729, 10837, 10861, 10867, 10889, 10891, 10909, 10949, 10957, 10973, 10979, 11027, 11119, 11149, 11173, 11239, 11273, 11311, 11321, 11369, 11393] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([9539, 9859, 9907, 9923, 10651, 10667, 10891, 10979, 11027] : List ℕ), q ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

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
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([8863, 8867, 8923, 8929, 8951, 9001, 9041, 9049, 9109, 9127, 9161, 9239, 9241, 9257, 9277, 9293, 9343, 9421, 9439, 9533] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 8863) (X := 2 ^ 8863 - 2 ^ 4432 + 1) (Y := (2 ^ 8863 + 2 ^ 4432 + 1) / 5) (hD 8863 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8867) (X := 60827621) (Y := (2 ^ (2 * 8867) + 1) / (5 * 60827621)) (hD 8867 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8923) (X := 2083325298286602053) (Y := (2 ^ (2 * 8923) + 1) / (5 * 2083325298286602053)) (hD 8923 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8929) (X := 9009060806463903865202429) (Y := (2 ^ (2 * 8929) + 1) / (5 * 9009060806463903865202429)) (hD 8929 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8951) (X := 2 ^ 8951 - 2 ^ 4476 + 1) (Y := (2 ^ 8951 + 2 ^ 4476 + 1) / 5) (hD 8951 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9001) (X := 18939832193) (Y := (2 ^ (2 * 9001) + 1) / (5 * 18939832193)) (hD 9001 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9041) (X := 29826649126708277) (Y := (2 ^ (2 * 9041) + 1) / (5 * 29826649126708277)) (hD 9041 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9049) (X := 3049574870619113) (Y := (2 ^ (2 * 9049) + 1) / (5 * 3049574870619113)) (hD 9049 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9109) (X := 2 ^ 9109 + 2 ^ 4555 + 1) (Y := (2 ^ 9109 - 2 ^ 4555 + 1) / 5) (hD 9109 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9127) (X := 2 ^ 9127 - 2 ^ 4564 + 1) (Y := (2 ^ 9127 + 2 ^ 4564 + 1) / 5) (hD 9127 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9161) (X := 137225566936788442337) (Y := (2 ^ (2 * 9161) + 1) / (5 * 137225566936788442337)) (hD 9161 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9239) (X := 2 ^ 9239 - 2 ^ 4620 + 1) (Y := (2 ^ 9239 + 2 ^ 4620 + 1) / 5) (hD 9239 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9241) (X := 1506270411651053) (Y := (2 ^ (2 * 9241) + 1) / (5 * 1506270411651053)) (hD 9241 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9257) (X := 122821877) (Y := (2 ^ (2 * 9257) + 1) / (5 * 122821877)) (hD 9257 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9277) (X := 2 ^ 9277 + 2 ^ 4639 + 1) (Y := (2 ^ 9277 - 2 ^ 4639 + 1) / 5) (hD 9277 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9293) (X := 2 ^ 9293 + 2 ^ 4647 + 1) (Y := (2 ^ 9293 - 2 ^ 4647 + 1) / 5) (hD 9293 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9343) (X := 2 ^ 9343 - 2 ^ 4672 + 1) (Y := (2 ^ 9343 + 2 ^ 4672 + 1) / 5) (hD 9343 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9421) (X := 2 ^ 9421 + 2 ^ 4711 + 1) (Y := (2 ^ 9421 - 2 ^ 4711 + 1) / 5) (hD 9421 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9439) (X := 2 ^ 9439 - 2 ^ 4720 + 1) (Y := (2 ^ 9439 + 2 ^ 4720 + 1) / 5) (hD 9439 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9533) (X := 2 ^ 9533 + 2 ^ 4767 + 1) (Y := (2 ^ 9533 - 2 ^ 4767 + 1) / 5) (hD 9533 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([9631, 9661, 9679, 9697, 9719, 9769, 9817, 9851, 9887, 9901, 9973, 10007, 10099, 10111, 10151, 10301, 10357, 10429, 10433, 10487] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 9631) (X := 2 ^ 9631 - 2 ^ 4816 + 1) (Y := (2 ^ 9631 + 2 ^ 4816 + 1) / 5) (hD 9631 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9661) (X := 2 ^ 9661 + 2 ^ 4831 + 1) (Y := (2 ^ 9661 - 2 ^ 4831 + 1) / 5) (hD 9661 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9679) (X := 2 ^ 9679 - 2 ^ 4840 + 1) (Y := (2 ^ 9679 + 2 ^ 4840 + 1) / 5) (hD 9679 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9697) (X := 2153624024501560301) (Y := (2 ^ (2 * 9697) + 1) / (5 * 2153624024501560301)) (hD 9697 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9719) (X := 2 ^ 9719 - 2 ^ 4860 + 1) (Y := (2 ^ 9719 + 2 ^ 4860 + 1) / 5) (hD 9719 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9769) (X := 13814065626386858130281) (Y := (2 ^ (2 * 9769) + 1) / (5 * 13814065626386858130281)) (hD 9769 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9817) (X := 5231607543178841633) (Y := (2 ^ (2 * 9817) + 1) / (5 * 5231607543178841633)) (hD 9817 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9851) (X := 656705699674887518260361) (Y := (2 ^ (2 * 9851) + 1) / (5 * 656705699674887518260361)) (hD 9851 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9887) (X := 2 ^ 9887 - 2 ^ 4944 + 1) (Y := (2 ^ 9887 + 2 ^ 4944 + 1) / 5) (hD 9887 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9901) (X := 2 ^ 9901 + 2 ^ 4951 + 1) (Y := (2 ^ 9901 - 2 ^ 4951 + 1) / 5) (hD 9901 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 9973) (X := 2 ^ 9973 + 2 ^ 4987 + 1) (Y := (2 ^ 9973 - 2 ^ 4987 + 1) / 5) (hD 9973 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10007) (X := 2 ^ 10007 - 2 ^ 5004 + 1) (Y := (2 ^ 10007 + 2 ^ 5004 + 1) / 5) (hD 10007 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10099) (X := 249650822029339301) (Y := (2 ^ (2 * 10099) + 1) / (5 * 249650822029339301)) (hD 10099 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10111) (X := 2 ^ 10111 - 2 ^ 5056 + 1) (Y := (2 ^ 10111 + 2 ^ 5056 + 1) / 5) (hD 10111 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10151) (X := 2 ^ 10151 - 2 ^ 5076 + 1) (Y := (2 ^ 10151 + 2 ^ 5076 + 1) / 5) (hD 10151 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10301) (X := 2 ^ 10301 + 2 ^ 5151 + 1) (Y := (2 ^ 10301 - 2 ^ 5151 + 1) / 5) (hD 10301 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10357) (X := 2 ^ 10357 + 2 ^ 5179 + 1) (Y := (2 ^ 10357 - 2 ^ 5179 + 1) / 5) (hD 10357 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10429) (X := 2 ^ 10429 + 2 ^ 5215 + 1) (Y := (2 ^ 10429 - 2 ^ 5215 + 1) / 5) (hD 10429 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10433) (X := 333857) (Y := (2 ^ (2 * 10433) + 1) / (5 * 333857)) (hD 10433 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10487) (X := 2 ^ 10487 - 2 ^ 5244 + 1) (Y := (2 ^ 10487 + 2 ^ 5244 + 1) / 5) (hD 10487 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([10529, 10531, 10559, 10607, 10691, 10723, 10729, 10837, 10861, 10867, 10889, 10909, 10949, 10957, 10973, 11119, 11149, 11173, 11239, 11273] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 10529) (X := 17940578797941373771119941) (Y := (2 ^ (2 * 10529) + 1) / (5 * 17940578797941373771119941)) (hD 10529 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10531) (X := 630375213601756888637) (Y := (2 ^ (2 * 10531) + 1) / (5 * 630375213601756888637)) (hD 10531 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10559) (X := 2 ^ 10559 - 2 ^ 5280 + 1) (Y := (2 ^ 10559 + 2 ^ 5280 + 1) / 5) (hD 10559 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10607) (X := 2 ^ 10607 - 2 ^ 5304 + 1) (Y := (2 ^ 10607 + 2 ^ 5304 + 1) / 5) (hD 10607 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10691) (X := 21889753821017) (Y := (2 ^ (2 * 10691) + 1) / (5 * 21889753821017)) (hD 10691 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10723) (X := 551728030449053) (Y := (2 ^ (2 * 10723) + 1) / (5 * 551728030449053)) (hD 10723 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10729) (X := 26164468973) (Y := (2 ^ (2 * 10729) + 1) / (5 * 26164468973)) (hD 10729 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10837) (X := 2 ^ 10837 + 2 ^ 5419 + 1) (Y := (2 ^ 10837 - 2 ^ 5419 + 1) / 5) (hD 10837 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10861) (X := 2 ^ 10861 + 2 ^ 5431 + 1) (Y := (2 ^ 10861 - 2 ^ 5431 + 1) / 5) (hD 10861 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10867) (X := 126284915309640751217) (Y := (2 ^ (2 * 10867) + 1) / (5 * 126284915309640751217)) (hD 10867 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10889) (X := 3445765421794649) (Y := (2 ^ (2 * 10889) + 1) / (5 * 3445765421794649)) (hD 10889 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10909) (X := 2 ^ 10909 + 2 ^ 5455 + 1) (Y := (2 ^ 10909 - 2 ^ 5455 + 1) / 5) (hD 10909 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10949) (X := 2 ^ 10949 + 2 ^ 5475 + 1) (Y := (2 ^ 10949 - 2 ^ 5475 + 1) / 5) (hD 10949 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10957) (X := 2 ^ 10957 + 2 ^ 5479 + 1) (Y := (2 ^ 10957 - 2 ^ 5479 + 1) / 5) (hD 10957 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 10973) (X := 2 ^ 10973 + 2 ^ 5487 + 1) (Y := (2 ^ 10973 - 2 ^ 5487 + 1) / 5) (hD 10973 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 11119) (X := 2 ^ 11119 - 2 ^ 5560 + 1) (Y := (2 ^ 11119 + 2 ^ 5560 + 1) / 5) (hD 11119 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 11149) (X := 2 ^ 11149 + 2 ^ 5575 + 1) (Y := (2 ^ 11149 - 2 ^ 5575 + 1) / 5) (hD 11149 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 11173) (X := 2 ^ 11173 + 2 ^ 5587 + 1) (Y := (2 ^ 11173 - 2 ^ 5587 + 1) / 5) (hD 11173 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 11239) (X := 2 ^ 11239 - 2 ^ 5620 + 1) (Y := (2 ^ 11239 + 2 ^ 5620 + 1) / 5) (hD 11239 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 11273) (X := 1857770018417) (Y := (2 ^ (2 * 11273) + 1) / (5 * 1857770018417)) (hD 11273 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11311, 11369, 11393] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 11311) (X := 2 ^ 11311 - 2 ^ 5656 + 1) (Y := (2 ^ 11311 + 2 ^ 5656 + 1) / 5) (hD 11311 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 11369) (X := 1940233541) (Y := (2 ^ (2 * 11369) + 1) / (5 * 1940233541)) (hD 11369 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 11393) (X := 17727509) (Y := (2 ^ (2 * 11393) + 1) / (5 * 17727509)) (hD 11393 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem cover : ∀ q ∈ ([8863, 8867, 8923, 8929, 8951, 9001, 9041, 9049, 9109, 9127, 9161, 9239, 9241, 9257, 9277, 9293, 9343, 9421, 9439, 9497, 9533, 9539, 9631, 9661, 9679, 9697, 9719, 9769, 9817, 9851, 9859, 9887, 9901, 9907, 9923, 9973, 10007, 10099, 10111, 10151, 10301, 10357, 10429, 10433, 10487, 10513, 10529, 10531, 10559, 10607, 10651, 10667, 10691, 10723, 10729, 10837, 10861, 10867, 10889, 10891, 10909, 10949, 10957, 10973, 10979, 11027, 11119, 11149, 11173, 11239, 11273, 11311, 11321, 11369, 11393] : List ℕ), q ∈ ([9497, 10513, 11321] : List ℕ) ∨ q ∈ ([9539, 9859, 9907, 9923, 10651, 10667, 10891, 10979, 11027] : List ℕ) ∨ q ∈ ([8863, 8867, 8923, 8929, 8951, 9001, 9041, 9049, 9109, 9127, 9161, 9239, 9241, 9257, 9277, 9293, 9343, 9421, 9439, 9533] : List ℕ) ∨ q ∈ ([9631, 9661, 9679, 9697, 9719, 9769, 9817, 9851, 9887, 9901, 9973, 10007, 10099, 10111, 10151, 10301, 10357, 10429, 10433, 10487] : List ℕ) ∨ q ∈ ([10529, 10531, 10559, 10607, 10691, 10723, 10729, 10837, 10861, 10867, 10889, 10909, 10949, 10957, 10973, 11119, 11149, 11173, 11239, 11273] : List ℕ) ∨ q ∈ ([11311, 11369, 11393] : List ℕ) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 x9 hK hy => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  obtain ⟨q, hq, h7, hle, hd⟩ := hy
  have hR : q ∈ ([8863, 8867, 8923, 8929, 8951, 9001, 9041, 9049, 9109, 9127, 9161, 9239, 9241, 9257, 9277, 9293, 9343, 9421, 9439, 9497, 9533, 9539, 9631, 9661, 9679, 9697, 9719, 9769, 9817, 9851, 9859, 9887, 9901, 9907, 9923, 9973, 10007, 10099, 10111, 10151, 10301, 10357, 10429, 10433, 10487, 10513, 10529, 10531, 10559, 10607, 10651, 10667, 10691, 10723, 10729, 10837, 10861, 10867, 10889, 10891, 10909, 10949, 10957, 10973, 10979, 11027, 11119, 11149, 11173, 11239, 11273, 11311, 11321, 11369, 11393] : List ℕ) := by
    by_contra hR
    exact hK q hq h7 hle hR hd
  rcases cover q hR with c1 | c2 | k0 | k1 | k2 | k3
  · have := g1 n h hiff he hpar x4 x5 x6 x7 x8 x9 hK ⟨q, c1, hd⟩
    omega
  · have := g2 n h hiff he hpar x4 x5 x6 x7 x8 x9 hK ⟨q, c2, hd⟩
    omega
  · exact (ak_0 hP hzP E hpar q k0 hd).elim
  · exact (ak_1 hP hzP E hpar q k1 hd).elim
  · exact (ak_2 hP hzP E hpar q k2 hd).elim
  · exact (ak_3 hP hzP E hpar q k3 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
