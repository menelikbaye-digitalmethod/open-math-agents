import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R4_H2_R1

/-!
# The exceptional sole-17 support with 11 supplying 3

For large dyadic exponent the exceptional support also requires primes 61
and 67. The prime-factor balance rejects nine odd divisors of the dyadic
exponent via explicit divisors of the binary seed. Five exact 2-adic orders
of the exponent of 17 are rejected via divisors of the other seed. The
contradictions use repeated or competing supplies of a simple prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R4_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop := ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) ∧
      n.factorization 17 % 32 = 0 ∧ padicValNat 2 n % 8 = 4 ∧
      11 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n) → 63 < padicValNat 2 n → 61 ∣ n ∧ 67 ∣ n

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) ∧
      n.factorization 17 % 32 = 0 ∧ padicValNat 2 n % 8 = 4 ∧
      11 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n) →
  61 ∣ n → 67 ∣ n →
  (∀ r ∈ ([3,5,11,13,17,19,29,31,41] : List ℕ), ¬ r ∣ padicValNat 2 n) →
  n.factorization 17 % 256 = 0 →
  n.factorization 17 % 8192 ≠ 4096 →
  n.factorization 17 % 16384 ≠ 8192 →
  padicValNat 2 n ≤ A

theorem liftOdd {q b d t : ℕ} (h : q ∣ b ^ d + 1) :
    q ∣ b ^ (d * (2 * t + 1)) + 1 := by
  have odd : Odd (2*t+1) := ⟨t, rfl⟩
  rw [pow_mul]
  exact h.trans (by simpa using odd.nat_add_dvd_pow_add_pow (b^d) 1)

theorem doubleMod {b q d d' r s : ℕ} (hd : d'=d+d)
    (h : b^d % q = r) (hs : r*r % q = s) : b^d' % q = s := by
  rw [hd, pow_add, Nat.mul_mod, h]
  exact hs

theorem dvdOfResidue {b q d r : ℕ} (h : b^d % q = r)
    (hq : 1 < q) (hr : r+1=q) : q ∣ b^d + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h, Nat.mod_eq_of_lt hq, hr, Nat.mod_self]

theorem prime241 : Nat.Prime 241 := by norm_num
theorem prime61681 : Nat.Prime 61681 := by norm_num
theorem prime353 : Nat.Prime 353 := by norm_num
theorem prime858001 : Nat.Prime 858001 := by norm_num
theorem prime354689 : Nat.Prime 354689 := by norm_num
theorem prime1217 : Nat.Prime 1217 := by norm_num
theorem prime59393 : Nat.Prime 59393 := by norm_num
theorem prime290657 : Nat.Prime 290657 := by norm_num
theorem prime13121 : Nat.Prime 13121 := by norm_num
theorem prime1409 : Nat.Prime 1409 := by norm_num
theorem prime769 : Nat.Prime 769 := by norm_num
theorem prime3329 : Nat.Prime 3329 := by norm_num
theorem prime4169729 : Nat.Prime 4169729 := by norm_num
theorem prime65537 : Nat.Prime 65537 := by norm_num
theorem prime337 : Nat.Prime 337 := by norm_num
theorem prime30841 : Nat.Prime 30841 := by norm_num
theorem binarySeed3 : 241 ∣ 2^12 + 1 := by decide +kernel

theorem binaryExponent3 {a u : ℕ} (ha : a%8=4) (hu : a=3*u) :
    12 * (2*(a/24)+1) = a := by omega

theorem binarySeed5 : 61681 ∣ 2^20 + 1 := by decide +kernel

theorem binaryExponent5 {a u : ℕ} (ha : a%8=4) (hu : a=5*u) :
    20 * (2*(a/40)+1) = a := by omega

theorem binarySeed11 : 353 ∣ 2^44 + 1 := by decide +kernel

theorem binaryExponent11 {a u : ℕ} (ha : a%8=4) (hu : a=11*u) :
    44 * (2*(a/88)+1) = a := by omega

theorem binarySeed13 : 858001 ∣ 2^52 + 1 := by decide +kernel

theorem binaryExponent13 {a u : ℕ} (ha : a%8=4) (hu : a=13*u) :
    52 * (2*(a/104)+1) = a := by omega

theorem binarySeed17 : 354689 ∣ 2^68 + 1 := by decide +kernel

theorem binaryExponent17 {a u : ℕ} (ha : a%8=4) (hu : a=17*u) :
    68 * (2*(a/136)+1) = a := by omega

theorem binarySeed19 : 1217 ∣ 2^76 + 1 := by decide +kernel

theorem binaryExponent19 {a u : ℕ} (ha : a%8=4) (hu : a=19*u) :
    76 * (2*(a/152)+1) = a := by omega

theorem binarySeed29 : 59393 ∣ 2^116 + 1 := by decide +kernel

theorem binaryExponent29 {a u : ℕ} (ha : a%8=4) (hu : a=29*u) :
    116 * (2*(a/232)+1) = a := by omega

theorem binarySeed31 : 290657 ∣ 2^124 + 1 := by decide +kernel

theorem binaryExponent31 {a u : ℕ} (ha : a%8=4) (hu : a=31*u) :
    124 * (2*(a/248)+1) = a := by omega

theorem binarySeed41 : 13121 ∣ 2^164 + 1 := by decide +kernel

theorem binaryExponent41 {a u : ℕ} (ha : a%8=4) (hu : a=41*u) :
    164 * (2*(a/328)+1) = a := by omega

theorem repeatedSeed32 : 1409 ∣ 17^32 + 1 := by
  have h1 : 17^1 % 1409 = 17 := by decide
  have h2 : 17^2 % 1409 = 289 := @doubleMod 17 1409 1 2 17 289 rfl h1 (by decide +kernel)
  have h4 : 17^4 % 1409 = 390 := @doubleMod 17 1409 2 4 289 390 rfl h2 (by decide +kernel)
  have h8 : 17^8 % 1409 = 1337 := @doubleMod 17 1409 4 8 390 1337 rfl h4 (by decide +kernel)
  have h16 : 17^16 % 1409 = 957 := @doubleMod 17 1409 8 16 1337 957 rfl h8 (by decide +kernel)
  have h32 : 17^32 % 1409 = 1408 := @doubleMod 17 1409 16 32 957 1408 rfl h16 (by decide +kernel)
  exact @dvdOfResidue 17 1409 32 1408 h32 (by decide) rfl

theorem repeatedSeed64 : 769 ∣ 17^64 + 1 := by
  have h1 : 17^1 % 769 = 17 := by decide
  have h2 : 17^2 % 769 = 289 := @doubleMod 17 769 1 2 17 289 rfl h1 (by decide +kernel)
  have h4 : 17^4 % 769 = 469 := @doubleMod 17 769 2 4 289 469 rfl h2 (by decide +kernel)
  have h8 : 17^8 % 769 = 27 := @doubleMod 17 769 4 8 469 27 rfl h4 (by decide +kernel)
  have h16 : 17^16 % 769 = 729 := @doubleMod 17 769 8 16 27 729 rfl h8 (by decide +kernel)
  have h32 : 17^32 % 769 = 62 := @doubleMod 17 769 16 32 729 62 rfl h16 (by decide +kernel)
  have h64 : 17^64 % 769 = 768 := @doubleMod 17 769 32 64 62 768 rfl h32 (by decide +kernel)
  exact @dvdOfResidue 17 769 64 768 h64 (by decide) rfl

theorem repeatedSeed128 : 3329 ∣ 17^128 + 1 := by
  have h1 : 17^1 % 3329 = 17 := by decide
  have h2 : 17^2 % 3329 = 289 := @doubleMod 17 3329 1 2 17 289 rfl h1 (by decide +kernel)
  have h4 : 17^4 % 3329 = 296 := @doubleMod 17 3329 2 4 289 296 rfl h2 (by decide +kernel)
  have h8 : 17^8 % 3329 = 1062 := @doubleMod 17 3329 4 8 296 1062 rfl h4 (by decide +kernel)
  have h16 : 17^16 % 3329 = 2642 := @doubleMod 17 3329 8 16 1062 2642 rfl h8 (by decide +kernel)
  have h32 : 17^32 % 3329 = 2580 := @doubleMod 17 3329 16 32 2642 2580 rfl h16 (by decide +kernel)
  have h64 : 17^64 % 3329 = 1729 := @doubleMod 17 3329 32 64 2580 1729 rfl h32 (by decide +kernel)
  have h128 : 17^128 % 3329 = 3328 := @doubleMod 17 3329 64 128 1729 3328 rfl h64 (by decide +kernel)
  exact @dvdOfResidue 17 3329 128 3328 h128 (by decide) rfl

theorem repeatedSeed4096 : 4169729 ∣ 17^4096 + 1 := by
  have h1 : 17^1 % 4169729 = 17 := by decide
  have h2 : 17^2 % 4169729 = 289 := @doubleMod 17 4169729 1 2 17 289 rfl h1 (by decide +kernel)
  have h4 : 17^4 % 4169729 = 83521 := @doubleMod 17 4169729 2 4 289 83521 rfl h2 (by decide +kernel)
  have h8 : 17^8 % 4169729 = 3970553 := @doubleMod 17 4169729 4 8 83521 3970553 rfl h4 (by decide +kernel)
  have h16 : 17^16 % 4169729 = 277270 := @doubleMod 17 4169729 8 16 3970553 277270 rfl h8 (by decide +kernel)
  have h32 : 17^32 % 4169729 = 1359327 := @doubleMod 17 4169729 16 32 277270 1359327 rfl h16 (by decide +kernel)
  have h64 : 17^64 % 4169729 = 353598 := @doubleMod 17 4169729 32 64 1359327 353598 rfl h32 (by decide +kernel)
  have h128 : 17^128 % 4169729 = 2221539 := @doubleMod 17 4169729 64 128 353598 2221539 rfl h64 (by decide +kernel)
  have h256 : 17^256 % 4169729 = 2660327 := @doubleMod 17 4169729 128 256 2221539 2660327 rfl h128 (by decide +kernel)
  have h512 : 17^512 % 4169729 = 339023 := @doubleMod 17 4169729 256 512 2660327 339023 rfl h256 (by decide +kernel)
  have h1024 : 17^1024 % 4169729 = 2184373 := @doubleMod 17 4169729 512 1024 339023 2184373 rfl h512 (by decide +kernel)
  have h2048 : 17^2048 % 4169729 = 1962494 := @doubleMod 17 4169729 1024 2048 2184373 1962494 rfl h1024 (by decide +kernel)
  have h4096 : 17^4096 % 4169729 = 4169728 := @doubleMod 17 4169729 2048 4096 1962494 4169728 rfl h2048 (by decide +kernel)
  exact @dvdOfResidue 17 4169729 4096 4169728 h4096 (by decide) rfl

theorem repeatedSeed8192 : 65537 ∣ 17^8192 + 1 := by
  have h1 : 17^1 % 65537 = 17 := by decide
  have h2 : 17^2 % 65537 = 289 := @doubleMod 17 65537 1 2 17 289 rfl h1 (by decide +kernel)
  have h4 : 17^4 % 65537 = 17984 := @doubleMod 17 65537 2 4 289 17984 rfl h2 (by decide +kernel)
  have h8 : 17^8 % 65537 = 64698 := @doubleMod 17 65537 4 8 17984 64698 rfl h4 (by decide +kernel)
  have h16 : 17^16 % 65537 = 48551 := @doubleMod 17 65537 8 16 64698 48551 rfl h8 (by decide +kernel)
  have h32 : 17^32 % 65537 = 30322 := @doubleMod 17 65537 16 32 48551 30322 rfl h16 (by decide +kernel)
  have h64 : 17^64 % 65537 = 5111 := @doubleMod 17 65537 32 64 30322 5111 rfl h32 (by decide +kernel)
  have h128 : 17^128 % 65537 = 38595 := @doubleMod 17 65537 64 128 5111 38595 rfl h64 (by decide +kernel)
  have h256 : 17^256 % 65537 = 49089 := @doubleMod 17 65537 128 256 38595 49089 rfl h128 (by decide +kernel)
  have h512 : 17^512 % 65537 = 65505 := @doubleMod 17 65537 256 512 49089 65505 rfl h256 (by decide +kernel)
  have h1024 : 17^1024 % 65537 = 1024 := @doubleMod 17 65537 512 1024 65505 1024 rfl h512 (by decide +kernel)
  have h2048 : 17^2048 % 65537 = 65521 := @doubleMod 17 65537 1024 2048 1024 65521 rfl h1024 (by decide +kernel)
  have h4096 : 17^4096 % 65537 = 256 := @doubleMod 17 65537 2048 4096 65521 256 rfl h2048 (by decide +kernel)
  have h8192 : 17^8192 % 65537 = 65536 := @doubleMod 17 65537 4096 8192 256 65536 rfl h4096 (by decide +kernel)
  exact @dvdOfResidue 17 65537 8192 65536 h8192 (by decide) rfl


set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem sieveBalance {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+17^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*17^e*(∏ p ∈ P,p))
    (ha : a % 8 = 4) (he : e % 32 = 0) (h11 : 11 ∈ P) (h13 : 13 ∈ P) :
    (∀ r ∈ ([3,5,11,13,17,19,29,31,41] : List ℕ), ¬ r ∣ a) ∧
    e % 256 = 0 ∧ e % 8192 ≠ 4096 ∧ e % 16384 ≠ 8192 := by
  have hz : Nat.Prime 17 := by decide
  obtain ⟨S1,S2,S3,_,_,S6,S7,_⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have no3 {q : ℕ} (hq : q ∈ P) (hne : q ≠ 11) (hd : 3 ∣ q+1) : False :=
    hne (S3 3 (by decide) (by decide) (by decide) q hq 11 h11 hd (by decide))
  have no7 {q : ℕ} (hq : q ∈ P) (hne : q ≠ 13) (hd : 7 ∣ q+1) : False :=
    hne (S3 7 (by decide) (by decide) (by decide) q hq 13 h13 hd (by decide))
  have ha3 : ¬ 3 ∣ a := by
    intro hdiv
    obtain ⟨u, hu⟩ := hdiv
    have hd := liftOdd (b := 2) (d := 12) (t := a/24)
      (q := 241) binarySeed3
    rw [binaryExponent3 ha hu] at hd
    have hq := S2 241 prime241 (by decide) (by decide) hd
    exact S6 11 (by decide) (by decide) (by decide) 241 hq (by decide)
  have ha5 : ¬ 5 ∣ a := by
    intro hdiv
    obtain ⟨u, hu⟩ := hdiv
    have hd := liftOdd (b := 2) (d := 20) (t := a/40)
      (q := 61681) binarySeed5
    rw [binaryExponent5 ha hu] at hd
    have hq := S2 61681 prime61681 (by decide) (by decide) hd
    have hc := S1 30841 prime30841 (by decide) (by decide) 61681 hq (by decide)
    exact no7 hc (by decide) (by decide)
  have ha11 : ¬ 11 ∣ a := by
    intro hdiv
    obtain ⟨u, hu⟩ := hdiv
    have hd := liftOdd (b := 2) (d := 44) (t := a/88)
      (q := 353) binarySeed11
    rw [binaryExponent11 ha hu] at hd
    have hq := S2 353 prime353 (by decide) (by decide) hd
    exact no3 hq (by decide) (by decide)
  have ha13 : ¬ 13 ∣ a := by
    intro hdiv
    obtain ⟨u, hu⟩ := hdiv
    have hd := liftOdd (b := 2) (d := 52) (t := a/104)
      (q := 858001) binarySeed13
    rw [binaryExponent13 ha hu] at hd
    have hq := S2 858001 prime858001 (by decide) (by decide) hd
    have hc := S1 337 prime337 (by decide) (by decide) 858001 hq (by decide)
    exact S6 13 (by decide) (by decide) (by decide) 337 hc (by decide)
  have ha17 : ¬ 17 ∣ a := by
    intro hdiv
    obtain ⟨u, hu⟩ := hdiv
    have hd := liftOdd (b := 2) (d := 68) (t := a/136)
      (q := 354689) binarySeed17
    rw [binaryExponent17 ha hu] at hd
    have hq := S2 354689 prime354689 (by decide) (by decide) hd
    exact S6 3 (by decide) (by decide) (by decide) 354689 hq (by decide)
  have ha19 : ¬ 19 ∣ a := by
    intro hdiv
    obtain ⟨u, hu⟩ := hdiv
    have hd := liftOdd (b := 2) (d := 76) (t := a/152)
      (q := 1217) binarySeed19
    rw [binaryExponent19 ha hu] at hd
    have hq := S2 1217 prime1217 (by decide) (by decide) hd
    exact no3 hq (by decide) (by decide)
  have ha29 : ¬ 29 ∣ a := by
    intro hdiv
    obtain ⟨u, hu⟩ := hdiv
    have hd := liftOdd (b := 2) (d := 116) (t := a/232)
      (q := 59393) binarySeed29
    rw [binaryExponent29 ha hu] at hd
    have hq := S2 59393 prime59393 (by decide) (by decide) hd
    exact no3 hq (by decide) (by decide)
  have ha31 : ¬ 31 ∣ a := by
    intro hdiv
    obtain ⟨u, hu⟩ := hdiv
    have hd := liftOdd (b := 2) (d := 124) (t := a/248)
      (q := 290657) binarySeed31
    rw [binaryExponent31 ha hu] at hd
    have hq := S2 290657 prime290657 (by decide) (by decide) hd
    exact no3 hq (by decide) (by decide)
  have ha41 : ¬ 41 ∣ a := by
    intro hdiv
    obtain ⟨u, hu⟩ := hdiv
    have hd := liftOdd (b := 2) (d := 164) (t := a/328)
      (q := 13121) binarySeed41
    rw [binaryExponent41 ha hu] at hd
    have hq := S2 13121 prime13121 (by decide) (by decide) hd
    exact S6 3 (by decide) (by decide) (by decide) 13121 hq (by decide)
  have he32 : e % 64 ≠ 32 := by
    intro hrem
    have hd := liftOdd (b := 17) (d := 32) (t := e/64)
      (q := 1409) repeatedSeed32
    rw [show 32 * (2*(e/64)+1) = e by omega, Nat.add_comm] at hd
    have hq := S7 1409 prime1409 (by decide) (by decide) hd
    exact no3 hq (by decide) (by decide)
  have he64 : e % 128 ≠ 64 := by
    intro hrem
    have hd := liftOdd (b := 17) (d := 64) (t := e/128)
      (q := 769) repeatedSeed64
    rw [show 64 * (2*(e/128)+1) = e by omega, Nat.add_comm] at hd
    have hq := S7 769 prime769 (by decide) (by decide) hd
    exact no7 hq (by decide) (by decide)
  have he128 : e % 256 ≠ 128 := by
    intro hrem
    have hd := liftOdd (b := 17) (d := 128) (t := e/256)
      (q := 3329) repeatedSeed128
    rw [show 128 * (2*(e/256)+1) = e by omega, Nat.add_comm] at hd
    have hq := S7 3329 prime3329 (by decide) (by decide) hd
    exact S6 3 (by decide) (by decide) (by decide) 3329 hq (by decide)
  have he4096 : e % 8192 ≠ 4096 := by
    intro hrem
    have hd := liftOdd (b := 17) (d := 4096) (t := e/8192)
      (q := 4169729) repeatedSeed4096
    rw [show 4096 * (2*(e/8192)+1) = e by omega, Nat.add_comm] at hd
    have hq := S7 4169729 prime4169729 (by decide) (by decide) hd
    exact no3 hq (by decide) (by decide)
  have he8192 : e % 16384 ≠ 8192 := by
    intro hrem
    have hd := liftOdd (b := 17) (d := 8192) (t := e/16384)
      (q := 65537) repeatedSeed8192
    rw [show 8192 * (2*(e/16384)+1) = e by omega, Nat.add_comm] at hd
    have hq := S7 65537 prime65537 (by decide) (by decide) hd
    exact S6 3 (by decide) (by decide) (by decide) 65537 hq (by decide)
  refine ⟨?_, by omega, he4096, he8192⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha3
  · exact ha5
  · exact ha11
  · exact ha13
  · exact ha17
  · exact ha19
  · exact ha29
  · exact ha31
  · exact ha41

theorem supportSieve {n : ℕ} (h : (Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) ∧
      n.factorization 17 % 32 = 0 ∧ padicValNat 2 n % 8 = 4 ∧
      11 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n)) :
    (∀ r ∈ ([3,5,11,13,17,19,29,31,41] : List ℕ), ¬ r ∣ padicValNat 2 n) ∧
    n.factorization 17 % 256 = 0 ∧
    n.factorization 17 % 8192 ≠ 4096 ∧
    n.factorization 17 % 16384 ≠ 8192 := by
  obtain ⟨hu, hS, he, ha, h11, -, h13, -, -⟩ := h
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hu.2.ne' hS
  have hz : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,hzn,hu.2.ne'⟩
  have hp11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h11,hu.2.ne'⟩
  have hp13 : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,h13,hu.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hu hz (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact sieveBalance hP E ha he (by simp [hp11]) (by simp [hp13])

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R4_H2_R1.H2 := by
  intro classify ⟨A,hA⟩
  refine ⟨max 63 A, ?_⟩
  intro n hu hS he ha h11 hC
  obtain ⟨C,hC,hdiv⟩ := hC
  have eq : C = {7,13,31,43} := by simpa using hC
  subst C
  have hc : (Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) ∧
      n.factorization 17 % 32 = 0 ∧ padicValNat 2 n % 8 = 4 ∧
      11 ∣ n ∧ 7 ∣ n ∧ 13 ∣ n ∧ 31 ∣ n ∧ 43 ∣ n) := ⟨hu,hS,he,ha,h11,hdiv 7 (by decide),hdiv 13 (by decide),
    hdiv 31 (by decide), hdiv 43 (by decide)⟩
  by_cases hsmall : padicValNat 2 n ≤ 63
  · exact hsmall.trans (le_max_left _ _)
  obtain ⟨h61,h67⟩ := classify n hc (by omega)
  obtain ⟨havoid,he256,he4096,he8192⟩ := supportSieve hc
  exact (hA n hc h61 h67 havoid he256 he4096 he8192).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R4_H2_R1_H2_R1
