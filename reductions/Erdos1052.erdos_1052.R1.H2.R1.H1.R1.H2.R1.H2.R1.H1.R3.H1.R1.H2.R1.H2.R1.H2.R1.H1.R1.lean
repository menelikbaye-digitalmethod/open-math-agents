import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @muhuuh
--
-- The step: 5 is the only repeated odd prime of n, 5^4 exactly divides n, a = padicValNat 2 n = 2 mod 4, the
-- parent conditions, the sieve up to 9400 with 117 open primes R, and some prime 7..9400 (necessarily in R) divides a.
--
-- PROVED BELOW (two_sup, ak_<i>): if q is odd and q | a, then 2^(2q) + 1 | 2^a + 1 (a / (2q) is odd). Aurifeuillian
-- factorization: 2^(2q) + 1 = L * M, L = 2^q - 2^((q+1)/2) + 1, M = 2^q + 2^((q+1)/2) + 1.
-- If q = 7 mod 8 then L = 2 mod 3, 5 | M and M/5 = 2 mod 3 (5 divides neither L nor M/5); if q = 5 mod 8 the same
-- holds with L and M swapped. The two numbers are coprime, and each has a prime factor = 2 mod 3 (exists_prime_mod3);
-- both primes are odd, differ from 5 and divide 2^a + 1, so both are simple primes p of n with 3 | p + 1:
-- two suppliers of 3, which the balance equation forbids (facts). This kills the 53 primes q = 5, 7 mod 8 of R.
-- The same two-supplier argument works with X = r, Y = (2^(2q) + 1) / (5 r) for a known factor r = 2 mod 3 of
-- 2^(2q) + 1 (factordb; only divisibility, residues and coprimality are used, r need not be proved prime):
-- 58 more primes q = 1, 3 mod 8: 7411 (r = 2875469), 7417 (r = 29669), 7451 (r = 685493), 7457 (r = 954497), 7459 (r = 29837), 7481 (r = 1316657), 7507 (r = 30029), 7523 (r = 46913429), 7537 (r = 1205921), 7547 (r = 603761), 7577 (r = 60617), 7643 (r = 611441), 7649 (r = 113202673824368206715461394693), 7673 (r = 154933217), 7681 (r = 17359061), 7723 (r = 30893), 7753 (r = 31013), 7793 (r = 155861), 7867 (r = 31469), 7883 (r = 19724653409), 7907 (r = 639012113), 7937 (r = 1301669), 7993 (r = 31973), 8009 (r = 544613), 8011 (r = 2050817), 8017 (r = 32069), 8059 (r = 32237), 8081 (r = 40695917), 8161 (r = 326441), 8179 (r = 32717), 8209 (r = 525377), 8233 (r = 32933), 8243 (r = 14804429), 8273 (r = 860393), 8297 (r = 165941), 8329 (r = 33317), 8353 (r = 33413), 8369 (r = 167381), 8419 (r = 4377881), 8443 (r = 33773), 8467 (r = 541889), 8521 (r = 2385881), 8537 (r = 6849576581), 8539 (r = 34157), 8563 (r = 34253), 8609 (r = 327865157), 8627 (r = 172541), 8641 (r = 449333), 8681 (r = 694481), 8689 (r = 34757), 8699 (r = 69593), 8713 (r = 139409), 8731 (r = 139697), 8737 (r = 34949), 8753 (r = 571150757), 8779 (r = 35117), 8819 (r = 15203957), 8849 (r = 70793).
-- (111 of 117 primes in all; residues, divisibilities and coprimality re-checked by kernel arithmetic.)
-- For q = 1, 3 mod 8 the Aurifeuillian factor that is 2 mod 3 is the one divisible by 5 and the cofactor is
-- 1 mod 3, so this argument needs a genuine factor = 2 mod 3; the q with none known remain, split by q mod 8:
--   H1: some prime q = 1 mod 8 of R divides a (3: 7561, 7817, 7841).
--   H2: some prime q = 3 mod 8 of R divides a (3: 7603, 8147, 8387).
-- Both keep all conditions of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 9400 → q ∉ ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([7561, 7817, 7841] : List ℕ), q ∣ padicValNat 2 n) →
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
    (∀ q, q.Prime → 7 ≤ q → q ≤ 9400 → q ∉ ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q ∈ ([7603, 8147, 8387] : List ℕ), q ∣ padicValNat 2 n) →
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
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7583, 7589, 7607] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 7411) (X := 2875469) (Y := (2 ^ (2 * 7411) + 1) / (5 * 2875469)) (hD 7411 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7417) (X := 29669) (Y := (2 ^ (2 * 7417) + 1) / (5 * 29669)) (hD 7417 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7451) (X := 685493) (Y := (2 ^ (2 * 7451) + 1) / (5 * 685493)) (hD 7451 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7457) (X := 954497) (Y := (2 ^ (2 * 7457) + 1) / (5 * 954497)) (hD 7457 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7459) (X := 29837) (Y := (2 ^ (2 * 7459) + 1) / (5 * 29837)) (hD 7459 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7477) (X := 2 ^ 7477 + 2 ^ 3739 + 1) (Y := (2 ^ 7477 - 2 ^ 3739 + 1) / 5) (hD 7477 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7481) (X := 1316657) (Y := (2 ^ (2 * 7481) + 1) / (5 * 1316657)) (hD 7481 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7487) (X := 2 ^ 7487 - 2 ^ 3744 + 1) (Y := (2 ^ 7487 + 2 ^ 3744 + 1) / 5) (hD 7487 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7507) (X := 30029) (Y := (2 ^ (2 * 7507) + 1) / (5 * 30029)) (hD 7507 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7523) (X := 46913429) (Y := (2 ^ (2 * 7523) + 1) / (5 * 46913429)) (hD 7523 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7537) (X := 1205921) (Y := (2 ^ (2 * 7537) + 1) / (5 * 1205921)) (hD 7537 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7541) (X := 2 ^ 7541 + 2 ^ 3771 + 1) (Y := (2 ^ 7541 - 2 ^ 3771 + 1) / 5) (hD 7541 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7547) (X := 603761) (Y := (2 ^ (2 * 7547) + 1) / (5 * 603761)) (hD 7547 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7549) (X := 2 ^ 7549 + 2 ^ 3775 + 1) (Y := (2 ^ 7549 - 2 ^ 3775 + 1) / 5) (hD 7549 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7559) (X := 2 ^ 7559 - 2 ^ 3780 + 1) (Y := (2 ^ 7559 + 2 ^ 3780 + 1) / 5) (hD 7559 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7573) (X := 2 ^ 7573 + 2 ^ 3787 + 1) (Y := (2 ^ 7573 - 2 ^ 3787 + 1) / 5) (hD 7573 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7577) (X := 60617) (Y := (2 ^ (2 * 7577) + 1) / (5 * 60617)) (hD 7577 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7583) (X := 2 ^ 7583 - 2 ^ 3792 + 1) (Y := (2 ^ 7583 + 2 ^ 3792 + 1) / 5) (hD 7583 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7589) (X := 2 ^ 7589 + 2 ^ 3795 + 1) (Y := (2 ^ 7589 - 2 ^ 3795 + 1) / 5) (hD 7589 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7607) (X := 2 ^ 7607 - 2 ^ 3804 + 1) (Y := (2 ^ 7607 + 2 ^ 3804 + 1) / 5) (hD 7607 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7829, 7853, 7867, 7879] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 7621) (X := 2 ^ 7621 + 2 ^ 3811 + 1) (Y := (2 ^ 7621 - 2 ^ 3811 + 1) / 5) (hD 7621 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7639) (X := 2 ^ 7639 - 2 ^ 3820 + 1) (Y := (2 ^ 7639 + 2 ^ 3820 + 1) / 5) (hD 7639 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7643) (X := 611441) (Y := (2 ^ (2 * 7643) + 1) / (5 * 611441)) (hD 7643 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7649) (X := 113202673824368206715461394693) (Y := (2 ^ (2 * 7649) + 1) / (5 * 113202673824368206715461394693)) (hD 7649 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7669) (X := 2 ^ 7669 + 2 ^ 3835 + 1) (Y := (2 ^ 7669 - 2 ^ 3835 + 1) / 5) (hD 7669 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7673) (X := 154933217) (Y := (2 ^ (2 * 7673) + 1) / (5 * 154933217)) (hD 7673 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7681) (X := 17359061) (Y := (2 ^ (2 * 7681) + 1) / (5 * 17359061)) (hD 7681 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7687) (X := 2 ^ 7687 - 2 ^ 3844 + 1) (Y := (2 ^ 7687 + 2 ^ 3844 + 1) / 5) (hD 7687 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7703) (X := 2 ^ 7703 - 2 ^ 3852 + 1) (Y := (2 ^ 7703 + 2 ^ 3852 + 1) / 5) (hD 7703 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7717) (X := 2 ^ 7717 + 2 ^ 3859 + 1) (Y := (2 ^ 7717 - 2 ^ 3859 + 1) / 5) (hD 7717 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7723) (X := 30893) (Y := (2 ^ (2 * 7723) + 1) / (5 * 30893)) (hD 7723 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7727) (X := 2 ^ 7727 - 2 ^ 3864 + 1) (Y := (2 ^ 7727 + 2 ^ 3864 + 1) / 5) (hD 7727 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7741) (X := 2 ^ 7741 + 2 ^ 3871 + 1) (Y := (2 ^ 7741 - 2 ^ 3871 + 1) / 5) (hD 7741 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7753) (X := 31013) (Y := (2 ^ (2 * 7753) + 1) / (5 * 31013)) (hD 7753 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7789) (X := 2 ^ 7789 + 2 ^ 3895 + 1) (Y := (2 ^ 7789 - 2 ^ 3895 + 1) / 5) (hD 7789 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7793) (X := 155861) (Y := (2 ^ (2 * 7793) + 1) / (5 * 155861)) (hD 7793 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7829) (X := 2 ^ 7829 + 2 ^ 3915 + 1) (Y := (2 ^ 7829 - 2 ^ 3915 + 1) / 5) (hD 7829 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7853) (X := 2 ^ 7853 + 2 ^ 3927 + 1) (Y := (2 ^ 7853 - 2 ^ 3927 + 1) / 5) (hD 7853 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7867) (X := 31469) (Y := (2 ^ (2 * 7867) + 1) / (5 * 31469)) (hD 7867 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7879) (X := 2 ^ 7879 - 2 ^ 3940 + 1) (Y := (2 ^ 7879 + 2 ^ 3940 + 1) / 5) (hD 7879 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 7883) (X := 19724653409) (Y := (2 ^ (2 * 7883) + 1) / (5 * 19724653409)) (hD 7883 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7907) (X := 639012113) (Y := (2 ^ (2 * 7907) + 1) / (5 * 639012113)) (hD 7907 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7919) (X := 2 ^ 7919 - 2 ^ 3960 + 1) (Y := (2 ^ 7919 + 2 ^ 3960 + 1) / 5) (hD 7919 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7927) (X := 2 ^ 7927 - 2 ^ 3964 + 1) (Y := (2 ^ 7927 + 2 ^ 3964 + 1) / 5) (hD 7927 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7933) (X := 2 ^ 7933 + 2 ^ 3967 + 1) (Y := (2 ^ 7933 - 2 ^ 3967 + 1) / 5) (hD 7933 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7937) (X := 1301669) (Y := (2 ^ (2 * 7937) + 1) / (5 * 1301669)) (hD 7937 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7951) (X := 2 ^ 7951 - 2 ^ 3976 + 1) (Y := (2 ^ 7951 + 2 ^ 3976 + 1) / 5) (hD 7951 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 7993) (X := 31973) (Y := (2 ^ (2 * 7993) + 1) / (5 * 31973)) (hD 7993 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8009) (X := 544613) (Y := (2 ^ (2 * 8009) + 1) / (5 * 544613)) (hD 8009 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8011) (X := 2050817) (Y := (2 ^ (2 * 8011) + 1) / (5 * 2050817)) (hD 8011 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8017) (X := 32069) (Y := (2 ^ (2 * 8017) + 1) / (5 * 32069)) (hD 8017 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8039) (X := 2 ^ 8039 - 2 ^ 4020 + 1) (Y := (2 ^ 8039 + 2 ^ 4020 + 1) / 5) (hD 8039 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8053) (X := 2 ^ 8053 + 2 ^ 4027 + 1) (Y := (2 ^ 8053 - 2 ^ 4027 + 1) / 5) (hD 8053 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8059) (X := 32237) (Y := (2 ^ (2 * 8059) + 1) / (5 * 32237)) (hD 8059 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8069) (X := 2 ^ 8069 + 2 ^ 4035 + 1) (Y := (2 ^ 8069 - 2 ^ 4035 + 1) / 5) (hD 8069 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8081) (X := 40695917) (Y := (2 ^ (2 * 8081) + 1) / (5 * 40695917)) (hD 8081 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8093) (X := 2 ^ 8093 + 2 ^ 4047 + 1) (Y := (2 ^ 8093 - 2 ^ 4047 + 1) / 5) (hD 8093 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8101) (X := 2 ^ 8101 + 2 ^ 4051 + 1) (Y := (2 ^ 8101 - 2 ^ 4051 + 1) / 5) (hD 8101 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8111) (X := 2 ^ 8111 - 2 ^ 4056 + 1) (Y := (2 ^ 8111 + 2 ^ 4056 + 1) / 5) (hD 8111 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8117) (X := 2 ^ 8117 + 2 ^ 4059 + 1) (Y := (2 ^ 8117 - 2 ^ 4059 + 1) / 5) (hD 8117 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8389, 8419] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 8161) (X := 326441) (Y := (2 ^ (2 * 8161) + 1) / (5 * 326441)) (hD 8161 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8167) (X := 2 ^ 8167 - 2 ^ 4084 + 1) (Y := (2 ^ 8167 + 2 ^ 4084 + 1) / 5) (hD 8167 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8179) (X := 32717) (Y := (2 ^ (2 * 8179) + 1) / (5 * 32717)) (hD 8179 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8209) (X := 525377) (Y := (2 ^ (2 * 8209) + 1) / (5 * 525377)) (hD 8209 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8233) (X := 32933) (Y := (2 ^ (2 * 8233) + 1) / (5 * 32933)) (hD 8233 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8237) (X := 2 ^ 8237 + 2 ^ 4119 + 1) (Y := (2 ^ 8237 - 2 ^ 4119 + 1) / 5) (hD 8237 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8243) (X := 14804429) (Y := (2 ^ (2 * 8243) + 1) / (5 * 14804429)) (hD 8243 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8263) (X := 2 ^ 8263 - 2 ^ 4132 + 1) (Y := (2 ^ 8263 + 2 ^ 4132 + 1) / 5) (hD 8263 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8269) (X := 2 ^ 8269 + 2 ^ 4135 + 1) (Y := (2 ^ 8269 - 2 ^ 4135 + 1) / 5) (hD 8269 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8273) (X := 860393) (Y := (2 ^ (2 * 8273) + 1) / (5 * 860393)) (hD 8273 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8287) (X := 2 ^ 8287 - 2 ^ 4144 + 1) (Y := (2 ^ 8287 + 2 ^ 4144 + 1) / 5) (hD 8287 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8293) (X := 2 ^ 8293 + 2 ^ 4147 + 1) (Y := (2 ^ 8293 - 2 ^ 4147 + 1) / 5) (hD 8293 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8297) (X := 165941) (Y := (2 ^ (2 * 8297) + 1) / (5 * 165941)) (hD 8297 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8311) (X := 2 ^ 8311 - 2 ^ 4156 + 1) (Y := (2 ^ 8311 + 2 ^ 4156 + 1) / 5) (hD 8311 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8317) (X := 2 ^ 8317 + 2 ^ 4159 + 1) (Y := (2 ^ 8317 - 2 ^ 4159 + 1) / 5) (hD 8317 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8329) (X := 33317) (Y := (2 ^ (2 * 8329) + 1) / (5 * 33317)) (hD 8329 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8353) (X := 33413) (Y := (2 ^ (2 * 8353) + 1) / (5 * 33413)) (hD 8353 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8369) (X := 167381) (Y := (2 ^ (2 * 8369) + 1) / (5 * 167381)) (hD 8369 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8389) (X := 2 ^ 8389 + 2 ^ 4195 + 1) (Y := (2 ^ 8389 - 2 ^ 4195 + 1) / 5) (hD 8389 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8419) (X := 4377881) (Y := (2 ^ (2 * 8419) + 1) / (5 * 4377881)) (hD 8419 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 8429) (X := 2 ^ 8429 + 2 ^ 4215 + 1) (Y := (2 ^ 8429 - 2 ^ 4215 + 1) / 5) (hD 8429 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8443) (X := 33773) (Y := (2 ^ (2 * 8443) + 1) / (5 * 33773)) (hD 8443 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8447) (X := 2 ^ 8447 - 2 ^ 4224 + 1) (Y := (2 ^ 8447 + 2 ^ 4224 + 1) / 5) (hD 8447 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8467) (X := 541889) (Y := (2 ^ (2 * 8467) + 1) / (5 * 541889)) (hD 8467 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8501) (X := 2 ^ 8501 + 2 ^ 4251 + 1) (Y := (2 ^ 8501 - 2 ^ 4251 + 1) / 5) (hD 8501 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8521) (X := 2385881) (Y := (2 ^ (2 * 8521) + 1) / (5 * 2385881)) (hD 8521 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8537) (X := 6849576581) (Y := (2 ^ (2 * 8537) + 1) / (5 * 6849576581)) (hD 8537 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8539) (X := 34157) (Y := (2 ^ (2 * 8539) + 1) / (5 * 34157)) (hD 8539 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8543) (X := 2 ^ 8543 - 2 ^ 4272 + 1) (Y := (2 ^ 8543 + 2 ^ 4272 + 1) / 5) (hD 8543 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8563) (X := 34253) (Y := (2 ^ (2 * 8563) + 1) / (5 * 34253)) (hD 8563 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8573) (X := 2 ^ 8573 + 2 ^ 4287 + 1) (Y := (2 ^ 8573 - 2 ^ 4287 + 1) / 5) (hD 8573 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8597) (X := 2 ^ 8597 + 2 ^ 4299 + 1) (Y := (2 ^ 8597 - 2 ^ 4299 + 1) / 5) (hD 8597 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8609) (X := 327865157) (Y := (2 ^ (2 * 8609) + 1) / (5 * 327865157)) (hD 8609 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8627) (X := 172541) (Y := (2 ^ (2 * 8627) + 1) / (5 * 172541)) (hD 8627 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8641) (X := 449333) (Y := (2 ^ (2 * 8641) + 1) / (5 * 449333)) (hD 8641 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8647) (X := 2 ^ 8647 - 2 ^ 4324 + 1) (Y := (2 ^ 8647 + 2 ^ 4324 + 1) / 5) (hD 8647 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8669) (X := 2 ^ 8669 + 2 ^ 4335 + 1) (Y := (2 ^ 8669 - 2 ^ 4335 + 1) / 5) (hD 8669 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8681) (X := 694481) (Y := (2 ^ (2 * 8681) + 1) / (5 * 694481)) (hD 8681 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8689) (X := 34757) (Y := (2 ^ (2 * 8689) + 1) / (5 * 34757)) (hD 8689 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8693) (X := 2 ^ 8693 + 2 ^ 4347 + 1) (Y := (2 ^ 8693 - 2 ^ 4347 + 1) / 5) (hD 8693 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem ak_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hpar : m % 4 = 2) (q : ℕ) (hs : q ∈ ([8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ)) (hqa : q ∣ m) : False := by
  have hD : ∀ d : ℕ, d % 2 = 1 → d ∣ m → 2 ^ (2 * d) + 1 ∣ 2 ^ m + 1 :=
    fun d h1 h2 => tpd (mod_of_dvd_two_mod_four h2 h1 hpar)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_sup hP hzP E (q := 8699) (X := 69593) (Y := (2 ^ (2 * 8699) + 1) / (5 * 69593)) (hD 8699 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8713) (X := 139409) (Y := (2 ^ (2 * 8713) + 1) / (5 * 139409)) (hD 8713 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8719) (X := 2 ^ 8719 - 2 ^ 4360 + 1) (Y := (2 ^ 8719 + 2 ^ 4360 + 1) / 5) (hD 8719 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8731) (X := 139697) (Y := (2 ^ (2 * 8731) + 1) / (5 * 139697)) (hD 8731 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8737) (X := 34949) (Y := (2 ^ (2 * 8737) + 1) / (5 * 34949)) (hD 8737 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8741) (X := 2 ^ 8741 + 2 ^ 4371 + 1) (Y := (2 ^ 8741 - 2 ^ 4371 + 1) / 5) (hD 8741 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8753) (X := 571150757) (Y := (2 ^ (2 * 8753) + 1) / (5 * 571150757)) (hD 8753 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8779) (X := 35117) (Y := (2 ^ (2 * 8779) + 1) / (5 * 35117)) (hD 8779 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8807) (X := 2 ^ 8807 - 2 ^ 4404 + 1) (Y := (2 ^ 8807 + 2 ^ 4404 + 1) / 5) (hD 8807 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8819) (X := 15203957) (Y := (2 ^ (2 * 8819) + 1) / (5 * 15203957)) (hD 8819 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact two_sup hP hzP E (q := 8849) (X := 70793) (Y := (2 ^ (2 * 8849) + 1) / (5 * 70793)) (hD 8849 (by norm_num) hqa)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem cover : ∀ q ∈ ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ), q ∈ ([7561, 7817, 7841] : List ℕ) ∨ q ∈ ([7603, 8147, 8387] : List ℕ) ∨ q ∈ ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7573, 7577, 7583, 7589, 7607] : List ℕ) ∨ q ∈ ([7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7829, 7853, 7867, 7879] : List ℕ) ∨ q ∈ ([7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117] : List ℕ) ∨ q ∈ ([8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8389, 8419] : List ℕ) ∨ q ∈ ([8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693] : List ℕ) ∨ q ∈ ([8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ) := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, g1⟩ ⟨A2, g2⟩
  refine ⟨A1 + A2, fun n h hiff he hpar x4 x5 x6 x7 x8 hK hy => ?_⟩
  obtain ⟨hP, hzP, E⟩ := setup h hiff
  rw [he] at E
  obtain ⟨q, hq, h7, hle, hd⟩ := hy
  have hR : q ∈ ([7411, 7417, 7451, 7457, 7459, 7477, 7481, 7487, 7507, 7523, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7703, 7717, 7723, 7727, 7741, 7753, 7789, 7793, 7817, 7829, 7841, 7853, 7867, 7879, 7883, 7907, 7919, 7927, 7933, 7937, 7951, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8093, 8101, 8111, 8117, 8147, 8161, 8167, 8179, 8209, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8293, 8297, 8311, 8317, 8329, 8353, 8369, 8387, 8389, 8419, 8429, 8443, 8447, 8467, 8501, 8521, 8537, 8539, 8543, 8563, 8573, 8597, 8609, 8627, 8641, 8647, 8669, 8681, 8689, 8693, 8699, 8713, 8719, 8731, 8737, 8741, 8753, 8779, 8807, 8819, 8849] : List ℕ) := by
    by_contra hR
    exact hK q hq h7 hle hR hd
  rcases cover q hR with c1 | c2 | k0 | k1 | k2 | k3 | k4 | k5
  · have := g1 n h hiff he hpar x4 x5 x6 x7 x8 hK ⟨q, c1, hd⟩
    omega
  · have := g2 n h hiff he hpar x4 x5 x6 x7 x8 hK ⟨q, c2, hd⟩
    omega
  · exact (ak_0 hP hzP E hpar q k0 hd).elim
  · exact (ak_1 hP hzP E hpar q k1 hd).elim
  · exact (ak_2 hP hzP E hpar q k2 hd).elim
  · exact (ak_3 hP hzP E hpar q k3 hd).elim
  · exact (ak_4 hP hzP E hpar q k4 hd).elim
  · exact (ak_5 hP hzP E hpar q k5 hd).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
