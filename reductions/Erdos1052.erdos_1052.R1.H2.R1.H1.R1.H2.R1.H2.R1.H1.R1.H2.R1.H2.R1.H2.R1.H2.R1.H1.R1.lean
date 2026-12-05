import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @muhuuh
--
-- The step: 5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the
-- parent conditions, the sieve up to 13000 with 13 open primes R, and some prime 7..13000 (necessarily in R) divides a.
--
-- PROVED BELOW (two_sup, aur_kill): if q is odd and q | a, then 2^(2q) + 1 | 2^a + 1 (a / (2q) is odd). Aurifeuillian
-- factorization: 2^(2q) + 1 = L * M, L = 2^q - 2^((q+1)/2) + 1, M = 2^q + 2^((q+1)/2) + 1.
-- If q = 7 mod 8 then L = 2 mod 3, 5 | M and M/5 = 2 mod 3 (5 divides neither L nor M/5); if q = 5 mod 8 the same
-- holds with L and M swapped. The two numbers are coprime, and each has a prime factor = 2 mod 3 (exists_prime_mod3);
-- both primes are odd, differ from 5 and divide 2^a + 1, so both are simple primes p of n with 3 | p + 1:
-- two suppliers of 3, which the balance equation forbids (facts). So no q = 5, 7 mod 8 of R divides a
-- (8 primes; residues, divisibilities and coprimality re-checked by kernel arithmetic).
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is the one divisible by 5 and the cofactor is
-- 1 mod 3, so this argument needs a genuine prime factor; these remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of R divides a (3 primes).
--   H2: some prime q = 3 mod 8 of R divides a (2 primes).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 13000 → q ∉ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([11969, 12457, 12553] : List ℕ), q ∣ padicValNat 2 n) →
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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 13000 → q ∉ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([11971, 12979] : List ℕ), q ∣ padicValNat 2 n) →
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
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([11597, 11789, 12037, 12149, 12511, 12743, 12823, 12911] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 11597) (X := 2 ^ 11597 + 2 ^ 5799 + 1) (Y := (2 ^ 11597 - 2 ^ 5799 + 1) / 5) (hD 11597 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 11789) (X := 2 ^ 11789 + 2 ^ 5895 + 1) (Y := (2 ^ 11789 - 2 ^ 5895 + 1) / 5) (hD 11789 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 12037) (X := 2 ^ 12037 + 2 ^ 6019 + 1) (Y := (2 ^ 12037 - 2 ^ 6019 + 1) / 5) (hD 12037 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 12149) (X := 2 ^ 12149 + 2 ^ 6075 + 1) (Y := (2 ^ 12149 - 2 ^ 6075 + 1) / 5) (hD 12149 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 12511) (X := 2 ^ 12511 - 2 ^ 6256 + 1) (Y := (2 ^ 12511 + 2 ^ 6256 + 1) / 5) (hD 12511 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 12743) (X := 2 ^ 12743 - 2 ^ 6372 + 1) (Y := (2 ^ 12743 + 2 ^ 6372 + 1) / 5) (hD 12743 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 12823) (X := 2 ^ 12823 - 2 ^ 6412 + 1) (Y := (2 ^ 12823 + 2 ^ 6412 + 1) / 5) (hD 12823 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 12911) (X := 2 ^ 12911 - 2 ^ 6456 + 1) (Y := (2 ^ 12911 + 2 ^ 6456 + 1) / 5) (hD 12911 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 x9 hK hy => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  obtain ⟨q, hq, h7, hle, hd⟩ := hy
  have hR : q ∈ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ) := by
    by_contra hR
    exact hK q hq h7 hle hR hd
  have hcov : ∀ q ∈ ([11597, 11789, 11969, 11971, 12037, 12149, 12457, 12511, 12553, 12743, 12823, 12911, 12979] : List ℕ),
      q ∈ ([11969, 12457, 12553] : List ℕ) ∨ q ∈ ([11971, 12979] : List ℕ) ∨
      q ∈ ([11597, 11789, 12037, 12149, 12511, 12743, 12823, 12911] : List ℕ) := by decide +kernel
  rcases hcov q hR with c1 | c2 | c3
  · have := g1 n h hiff he hpar x4 x5 x6 x7 x8 x9 hK ⟨q, c1, hd⟩
    omega
  · have := g2 n h hiff he hpar x4 x5 x6 x7 x8 x9 hK ⟨q, c2, hd⟩
    omega
  · exact (aur_kill hP hzP E hpar q c3 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
