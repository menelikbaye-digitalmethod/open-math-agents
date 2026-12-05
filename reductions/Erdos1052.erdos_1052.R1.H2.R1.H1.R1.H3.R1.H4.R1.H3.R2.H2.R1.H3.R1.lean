import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Basic

-- A reduction of the residue-16 branch to two questions about prime divisors.
-- The common-period lemma controls prime powers as well as their prime bases.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1_H3_R1

theorem divisor_of_fermat_dvd_common {p r R : ℕ} (h : r ≤ R)
    (hp : p ∣ 2 ^ (2 ^ r) + 1) : p ∣ 2 ^ (2 ^ (R + 1)) - 1 := by
  have hsq : 2 ^ (2 ^ r) + 1 ∣ (2 ^ (2 ^ r)) ^ 2 - 1 := by
    refine ⟨2 ^ (2 ^ r) - 1, ?_⟩
    simpa using Nat.pow_two_sub_pow_two ((2 : ℕ) ^ (2 ^ r)) 1
  have hdiv : p ∣ 2 ^ (2 ^ (r + 1)) - 1 := by
    rw [pow_succ (2 : ℕ) r, pow_mul]
    exact hp.trans hsq
  exact hdiv.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.pow_dvd_pow 2 (by omega)))

theorem extend_period {p u v : ℕ} (hp : p ∣ 2^u-1) (huv : u ∣ v) :
    p ∣ 2^v-1 :=
  hp.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 huv)

theorem bounded_prime_period {p B : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hb : p ≤ B) :
    p ∣ 2^(B+2).factorial-1 := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hodd.symm
  have hf : p ∣ 2^(p-1)-1 :=
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp hc)
  apply extend_period hf (Nat.dvd_factorial _ _)
  · have := hp.two_le
    omega
  · omega

theorem seed_dvd_period_times_exponent {a L : ℕ} (ha : 0 < a) (hL : 0 < L)
    (heven : Even L) (hperiod : ∀ p : ℕ, p.Prime → p ∣ 2^a + 1 → p ∣ 2^L - 1) :
    2^a + 1 ∣ (2^L - 1) * a := by
  have hx : 1 < (2:ℕ)^L := Nat.one_lt_two_pow hL.ne'
  have hxa : 1 < ((2:ℕ)^L)^a := one_lt_pow₀ hx ha.ne'
  have hfirst : 2^a + 1 ∣ ((2:ℕ)^a)^2 - 1 := by
    refine ⟨2^a - 1, ?_⟩
    simpa using Nat.pow_two_sub_pow_two ((2:ℕ)^a) 1
  have hfull : 2^a + 1 ∣ ((2:ℕ)^L)^a - 1 := by
    rw [← pow_mul, mul_comm L a, pow_mul]
    exact hfirst.trans (Nat.pow_sub_one_dvd_pow_sub_one _ heven.two_dvd)
  apply (Nat.factorization_le_iff_dvd (by positivity)
    (mul_ne_zero (Nat.sub_ne_zero_of_lt hx) ha.ne')).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ 2^a+1
    · have hodd : Odd p := by
        apply hp.odd_of_ne_two
        intro heq
        subst p
        have ht : 2 ∣ (2:ℕ)^a := dvd_pow_self 2 ha.ne'
        have := (Nat.dvd_add_right ht).mp hd
        omega
      have hpx : ¬ p ∣ (2:ℕ)^L := by
        intro hbad
        have := hp.dvd_of_dvd_pow hbad
        have hp2 := (Nat.dvd_prime Nat.prime_two).mp this
        rcases hp2 with he | he
        · exact hp.ne_one he
        · rw [he] at hodd
          exact (by decide : ¬ Odd 2) hodd
      letI : Fact p.Prime := ⟨hp⟩
      have hlte := padicValNat.pow_sub_pow hodd hx (hperiod p hp hd) hpx ha.ne'
      simp only [one_pow] at hlte
      have hbound := (Nat.factorization_le_iff_dvd (by positivity)
        (Nat.sub_ne_zero_of_lt hxa)).mpr hfull p
      rw [Nat.factorization_mul (Nat.sub_ne_zero_of_lt hx) ha.ne', Finsupp.add_apply]
      simpa only [Nat.factorization_def _ hp, hlte] using hbound
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma twice_le_pow_two (b : ℕ) : 2 * b ≤ 2 ^ b := by
  cases b with
  | zero => decide
  | succ k =>
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega

theorem exponent_bound_of_dvd {a L : ℕ} (hL : 0 < L)
    (hd : 2 ^ a + 1 ∣ (2 ^ L - 1) * a) : a ≤ 2 * L := by
  by_cases h : a ≤ 2 * L
  · exact h
  have hpow : 1 < (2 : ℕ) ^ L := Nat.one_lt_pow (by omega) (by decide)
  have hpos : 0 < (2 ^ L - 1) * a := Nat.mul_pos (by omega) (by omega)
  have hu := Nat.le_of_dvd hpos hd
  have hrest := twice_le_pow_two (a - L)
  have hsmall : a < 2 ^ (a - L) := by omega
  have hle : (2 ^ L - 1) * a ≤ 2 ^ L * a := Nat.mul_le_mul_right a (by omega)
  have hlt : 2 ^ L * a < 2 ^ L * 2 ^ (a - L) :=
    Nat.mul_lt_mul_of_pos_left hsmall (by omega)
  rw [← pow_add, show L + (a - L) = a by omega] at hlt
  omega

-- One uniformly small prime divisor of the binary factor suffices in the first step.
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    let T := n.primeFactors
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → ¬ 5 ∣ n → a % 8 = 0 → 608 ≤ a →
    (∀ p ∈ T, p ≠ 2 → v p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ q ∈ T, q % 3 = 2 → v q % 2 = 0) →
    (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → v q % 4 = 0) →
    T.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ T, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧
      ∃ q ∈ T, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ v q).factorization z)) →
    (a % 16 = 8 → 257 ∈ S) →
    (a % 32 = 16 → 65537 ∈ S) →
    (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      v 257 % 4 = 0 ∧
      (v 257 % 8 = 4 → 17 ∈ S) ∧
      (v 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (v 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      v 65537 % 4 = 0 ∧
      (v 65537 % 8 = 4 → 17 ∈ S) ∧
      (v 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (v 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (v 641 % 16 = 8 → 17 ∈ S)) →
    a % 24 = 16 →
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ p ≤ P

-- At bounded Fermat index, bound only primes absent from the initial Fermat number.
def H2 : Prop :=
  ∀ R : ℕ, ∃ Q : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    let T := n.primeFactors
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → ¬ 5 ∣ n → a % 8 = 0 → 608 ≤ a →
    (∀ p ∈ T, p ≠ 2 → v p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ q ∈ T, q % 3 = 2 → v q % 2 = 0) →
    (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → v q % 4 = 0) →
    T.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨
      ∃ q ∈ T, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ v q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧
      ∃ q ∈ T, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ v q).factorization z)) →
    (a % 16 = 8 → 257 ∈ S) →
    (a % 32 = 16 → 65537 ∈ S) →
    (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      v 257 % 4 = 0 ∧
      (v 257 % 8 = 4 → 17 ∈ S) ∧
      (v 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (v 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      v 65537 % 4 = 0 ∧
      (v 65537 % 8 = 4 → 17 ∈ S) ∧
      (v 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (v 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (v 641 % 16 = 8 → 17 ∈ S)) →
    a % 24 = 16 →
    padicValNat 2 (a) ≤ R →
    ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 →
      ¬ p ∣ 2 ^ (2 ^ padicValNat 2 (a)) + 1 → p ≤ Q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1.H3 := by
  intro smallPrime outerPrimes
  obtain ⟨P, small⟩ := smallPrime
  let R := P + 2
  obtain ⟨Q, outer⟩ := outerPrimes R
  let U : ℕ := 2 ^ (R + 1)
  let V := (Q + 2).factorial
  let L := U * V
  have hL : 0 < L := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _)
  have hEven : Even L := by
    apply even_iff_two_dvd.mpr
    exact dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero R)) (dvd_mul_right U V)
  refine ⟨2 * L, ?_⟩
  intro n hUP S hmem hcard hcut hn3 hn5 hmod8 hlo hsim h3e h5e hodd hsup hfer hsp
    hmod16 hmod32 hmod64 hmod128 h257 h65537 h641 hres
  let a := padicValNat 2 n
  let r := padicValNat 2 a
  have ha : 0 < a := lt_of_lt_of_le (by decide : 0 < 608) hlo
  obtain ⟨p, hp, hpd, hpP⟩ := small n hUP S hmem hcard hcut hn3 hn5 hmod8 hlo hsim h3e h5e
    hodd hsup hfer hsp hmod16 hmod32 hmod64 hmod128 h257 h65537 h641 hres
  have hr : r ≤ R := by
    by_cases hr2 : 2 ≤ r
    · have hpow : 2 ^ r ∣ a := pow_padicValNat_dvd
      have hdiv := hfer r hr2 hpow p hp hpd
      have hp2 := hp.two_le
      have hsize := Nat.le_of_dvd (by omega : 0 < p - 1) hdiv
      have hself : r + 2 < 2 ^ (r + 2) := Nat.lt_two_pow_self
      dsimp only [R]
      omega
    · dsimp only [R]
      omega
  have houter := outer n hUP S hmem hcard hcut hn3 hn5 hmod8 hlo hsim h3e h5e
    hodd hsup hfer hsp hmod16 hmod32 hmod64 hmod128 h257 h65537 h641 hres hr
  apply exponent_bound_of_dvd hL
  apply seed_dvd_period_times_exponent ha hL hEven
  intro q hq hqd
  by_cases hqF : q ∣ 2 ^ (2 ^ r) + 1
  · exact extend_period (divisor_of_fermat_dvd_common hr hqF) (dvd_mul_right U V)
  · have hqQ := houter q hq hqd hqF
    have hqOdd : q ≠ 2 := by
      rintro rfl
      have ht : 2 ∣ (2 : ℕ) ^ a := dvd_pow_self 2 ha.ne'
      have bad : 2 ∣ 1 := (Nat.dvd_add_right ht).mp hqd
      exact (by decide : ¬ (2 ∣ (1 : ℕ))) bad
    exact extend_period (bounded_prime_period hq hqOdd hqQ) (dvd_mul_left V U)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1_H3_R1
