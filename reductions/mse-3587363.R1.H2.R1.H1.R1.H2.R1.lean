import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R1

namespace OMA.R_mse_3587363_R1_H2_R1_H1_R1_H2_R1

open Finset

theorem factorial_bound {offset size : ℕ} (width : size < 2 * offset) :
    size.factorial ≤ offset ^ size := by
  let factor := fun index : ℕ => index + 1
  have product : ∏ index ∈ range size, factor index = size.factorial :=
    (Nat.factorial_eq_prod_range_add_one size).symm
  have paired : ∀ index ∈ range size,
      factor index * factor (size - 1 - index) ≤ offset ^ 2 := by
    intro index member
    have lower := mem_range.mp member
    have total : factor index + factor (size - 1 - index) ≤ 2 * offset := by
      dsimp [factor]; omega
    have first := four_mul_le_sq_add (factor index) (factor (size - 1 - index))
    have second := Nat.pow_le_pow_left total 2
    nlinarith only [first, second]
  have bound := Finset.prod_le_prod' paired
  rw [Finset.prod_mul_distrib, Finset.prod_range_reflect, product] at bound
  simp only [Finset.prod_const, Finset.card_range] at bound
  rw [← pow_mul, Nat.mul_comm 2 size, pow_mul] at bound
  exact (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by simpa [pow_two] using bound)

theorem offset_bound {offset size : ℕ} (prime : offset.Prime) (large : 3 < offset)
    (lower : offset < size) (upper : size < 2 * offset) :
    size.factorial + offset ≤ offset ^ size := by
  have weak := factorial_bound upper
  have evenFact := Nat.dvd_factorial (by decide : 0 < 2) (by omega : 2 ≤ size)
  have oddPower := (prime.odd_of_ne_two (by omega)).pow (n := size)
  have strict : size.factorial < offset ^ size := lt_of_le_of_ne weak (by
    intro same
    exact oddPower.not_two_dvd_nat (same ▸ evenFact))
  obtain ⟨left, hleft⟩ := Nat.dvd_factorial prime.pos lower.le
  obtain ⟨right, hright⟩ := dvd_pow_self offset (by omega : size ≠ 0)
  have less : left < right := by nlinarith only [strict, hleft, hright]
  rw [hleft, hright]
  nlinarith only [Nat.mul_le_mul_left offset (show left + 1 ≤ right by omega)]

theorem nil_square_pow {ring : Type*} [CommRing ring] (step : ring) (nilpotent : step ^ 2 = 0)
    (degree : ℕ) : (1 + step) ^ degree = 1 + (degree : ring) * step := by
  induction degree with
  | zero => simp
  | succ degree ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (degree : ring) * nilpotent

theorem first_order_period {modulus degree : ℕ} (positive : 0 < modulus)
    (fixed : (1 + (modulus : ZMod (modulus ^ 2))) ^ (degree + 1) = 1 + modulus ∨
      (1 - (modulus : ZMod (modulus ^ 2))) ^ (degree + 1) = 1 - modulus) : modulus ∣ degree := by
  have square : (modulus : ZMod (modulus ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have vanishes : (degree : ZMod (modulus ^ 2)) * modulus = 0 := by
    rcases fixed with plus | minus
    · rw [nil_square_pow _ square, Nat.cast_add, Nat.cast_one] at plus
      linear_combination plus
    · rw [sub_eq_add_neg, nil_square_pow _ (by simpa using square), Nat.cast_add, Nat.cast_one] at minus
      linear_combination -minus
  have divides := (ZMod.natCast_eq_zero_iff (degree * modulus) (modulus ^ 2)).mp
    (by push_cast; exact vanishes)
  exact Nat.dvd_of_mul_dvd_mul_right positive (by simpa [pow_two] using divides)

theorem factorial_power_mod {offset size base degree modulus : ℕ}
    (equation : size.factorial + offset = base ^ degree) (divides : modulus ∣ size.factorial) :
    (base : ZMod modulus) ^ degree = offset := by
  have castEq := congrArg (fun value : ℕ => (value : ZMod modulus)) equation.symm
  push_cast at castEq
  simpa [(ZMod.natCast_eq_zero_iff _ _).mpr divides] using castEq

theorem even_square_factor {value size : ℕ} (large : 4 < value) (bounded : value ≤ size)
    (evenValue : 2 ∣ value) : value ^ 2 ∣ size.factorial := by
  apply OMA.R_mse_3587363_R1_H2_R1.square_dvd_of_composite large bounded
  intro prime
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp evenValue
  omega

def H1 : Prop := ∀ offset increment base : ℕ, offset.Prime → 3 < offset →
  0 < increment → increment < offset → (increment.factorial : ZMod offset) = 1 →
  offset ^ 3 ∣ (offset + increment).factorial + offset → Nat.ModEq 9 (offset ^ 2) 1 →
  (∀ modulus : ℕ, modulus ∣ (offset + increment).factorial → offset.Coprime modulus →
    3 ∣ modulus.totient → Nat.ModEq modulus (offset ^ (modulus.totient / 3)) 1) →
  (offset + increment).factorial + offset ≠ base ^ 3

def H2 : Prop := ∀ offset increment base exponent : ℕ, offset.Prime → 3 < offset →
  0 < increment → increment < offset → (increment.factorial : ZMod offset) = 1 →
  exponent.Prime → 5 ≤ exponent → 2 * exponent ≤ offset + increment →
  offset ^ exponent ∣ (offset + increment).factorial + offset →
  Nat.ModEq (exponent ^ 2) (offset ^ (exponent - 1)) 1 →
  (∀ modulus : ℕ, modulus ∣ (offset + increment).factorial → offset.Coprime modulus →
    exponent ∣ modulus.totient → Nat.ModEq modulus (offset ^ (modulus.totient / exponent)) 1) →
  (offset + increment).factorial + offset ≠ base ^ exponent

theorem pure_power_excluded : ∀ offset size degree : ℕ, offset.Prime → 3 < offset →
    offset < size → size < 2 * offset → 2 ≤ degree → Odd degree →
    size.factorial + offset ≠ offset ^ degree := by
  intro offset size exponent prime large lower upper exponentLarge oddExponent equation
  obtain ⟨degree, rfl⟩ : ∃ degree, exponent = degree + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  have bounded := (Nat.pow_le_pow_iff_right prime.one_lt).mp
    (equation ▸ offset_bound prime large lower upper)
  obtain ⟨half, halfEq⟩ := prime.odd_of_ne_two (by omega)
  have plusSquare : (offset + 1) ^ 2 ∣ size.factorial :=
    even_square_factor (by omega) (by omega) ⟨half + 1, by omega⟩
  have minusSquare : (offset - 1) ^ 2 ∣ size.factorial := by
    by_cases small : offset = 5
    · rw [small]
      exact (by decide : (5 - 1) ^ 2 ∣ Nat.factorial 6).trans
        (Nat.factorial_dvd_factorial (show 6 ≤ size by omega))
    · exact even_square_factor (by omega) (by omega) ⟨half, by omega⟩
  have plusDiv : offset + 1 ∣ degree := by
    apply first_order_period (by omega)
    right
    rw [show 1 - ((offset + 1 : ℕ) : ZMod ((offset + 1) ^ 2)) = -offset by push_cast; ring,
      oddExponent.neg_pow, factorial_power_mod equation plusSquare]
  have minusDiv : offset - 1 ∣ degree := by
    apply first_order_period (by omega)
    left
    rw [show 1 + ((offset - 1 : ℕ) : ZMod ((offset - 1) ^ 2)) = offset by
      rw [Nat.cast_sub (by omega : 1 ≤ offset)]; push_cast; ring,
      factorial_power_mod equation minusSquare]
  obtain ⟨multiple, multiplier⟩ := plusDiv
  have exactly : multiple = 1 := by
    by_cases more : 2 ≤ multiple
    · have := Nat.mul_le_mul_left (offset + 1) more
      omega
    · interval_cases multiple <;> simp_all <;> omega
  rw [exactly, Nat.mul_one] at multiplier
  rw [multiplier, show offset + 1 = (offset - 1) + 2 by omega] at minusDiv
  have impossible := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_right (dvd_refl _)).mp minusDiv)
  omega

theorem exponent_bound {offset size base exponent : ℕ}
    (prime : offset.Prime) (large : 3 < offset) (lower : offset < size)
    (upper : size < 2 * offset) (exponentLarge : 2 ≤ exponent) (oddExponent : Odd exponent)
    (equation : size.factorial + offset = base ^ exponent) :
    2 * exponent ≤ size ∧ offset ^ exponent ∣ size.factorial + offset := by
  have factor := Nat.dvd_factorial prime.pos lower.le
  have divides : offset ∣ base := prime.dvd_of_dvd_pow (equation ▸ dvd_add factor (dvd_refl _))
  obtain ⟨cofactor, hbase⟩ := divides
  have cofactorLarge : offset ≤ cofactor := by
    by_contra! small
    by_cases empty : cofactor = 0
    · rw [empty, Nat.mul_zero] at hbase
      simp [hbase, zero_pow (by omega : exponent ≠ 0)] at equation
      omega
    have part : cofactor ∣ base := hbase ▸ dvd_mul_left cofactor offset
    have partPow := part.trans (dvd_pow_self base (by omega : exponent ≠ 0))
    have partFact := Nat.dvd_factorial (Nat.pos_of_ne_zero empty) (by omega : cofactor ≤ size)
    have partOffset := (Nat.dvd_add_right partFact).mp (equation.symm ▸ partPow)
    rcases (Nat.dvd_prime prime).mp partOffset with single | equal
    · rw [single, Nat.mul_one] at hbase
      exact pure_power_excluded offset size exponent prime large lower upper exponentLarge oddExponent (hbase ▸ equation)
    · omega
  have minimum : offset ^ 2 ≤ base := by rw [hbase, pow_two]; exact Nat.mul_le_mul_left _ cofactorLarge
  constructor
  · apply (Nat.pow_le_pow_iff_right prime.one_lt).mp
    calc
      offset ^ (2 * exponent) = (offset ^ 2) ^ exponent := pow_mul _ _ _
      _ ≤ base ^ exponent := Nat.pow_le_pow_left minimum _
      _ = size.factorial + offset := equation.symm
      _ ≤ offset ^ size := offset_bound prime large lower upper
  · rw [equation, hbase, mul_pow]
    exact dvd_mul_right _ _

theorem factorial_euler_filter {offset size base exponent modulus : ℕ}
    (positive : 0 < exponent) (equation : size.factorial + offset = base ^ exponent)
    (factor : modulus ∣ size.factorial) (coprime : offset.Coprime modulus)
    (degreeDiv : exponent ∣ modulus.totient) :
    Nat.ModEq modulus (offset ^ (modulus.totient / exponent)) 1 := by
  have congruence : Nat.ModEq modulus (base ^ exponent) offset := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact factorial_power_mod equation factor
  have baseCoprime := (Nat.coprime_pow_left_iff positive base modulus).mp
    (show (base ^ exponent).Coprime modulus from congruence.gcd_eq.trans coprime)
  apply (congruence.symm.pow (modulus.totient / exponent)).trans
  rw [← pow_mul, Nat.mul_div_cancel' degreeDiv]
  exact Nat.ModEq.pow_totient baseCoprime

theorem square_of_small_factor {factor size : ℕ} (positive : 0 < factor)
    (bounded : 2 * factor ≤ size) : factor ^ 2 ∣ size.factorial := by
  have small := Nat.dvd_factorial positive (by omega : factor ≤ 2 * factor - 1)
  have twice := Nat.mul_dvd_mul_left (2 * factor) small
  have recur : (2 * factor).factorial = (2 * factor) * (2 * factor - 1).factorial := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * factor)] using Nat.factorial_succ (2 * factor - 1)
  rw [← recur] at twice
  exact (show factor ^ 2 ∣ 2 * factor * factor from ⟨2, by ring⟩).trans
    (twice.trans (Nat.factorial_dvd_factorial bounded))

theorem main : H1 → H2 → OMA.R_mse_3587363_R1_H2_R1_H1_R1.H2 := by
  intro cubes higher offset increment base degree prime large posInc lessInc factorialOne
    degreeLarge oddDegree equation
  let exponent := degree.minFac
  have primeExp : exponent.Prime := Nat.minFac_prime (by omega)
  have divisor : exponent ∣ degree := Nat.minFac_dvd _
  have oddExp := primeExp.odd_of_ne_two (by
    intro evenExp
    exact oddDegree.not_two_dvd_nat (evenExp ▸ divisor))
  obtain ⟨quotient, hdegree⟩ := divisor
  have reduced : (offset + increment).factorial + offset = (base ^ quotient) ^ exponent := by
    rw [equation, hdegree, Nat.mul_comm exponent quotient, pow_mul]
  obtain ⟨small, divides⟩ := exponent_bound prime large (by omega) (by omega)
    primeExp.two_le oddExp reduced
  have sieve := fun modulus => @factorial_euler_filter offset (offset + increment)
    (base ^ quotient) exponent modulus primeExp.pos reduced
  have totient : (exponent ^ 2).totient = exponent * (exponent - 1) := by
    simpa using Nat.totient_prime_pow_succ primeExp 1
  have wieferich := sieve (exponent ^ 2) (square_of_small_factor primeExp.pos small)
    (((Nat.coprime_primes prime primeExp).mpr (by omega)).pow_right 2)
    (totient ▸ dvd_mul_right exponent (exponent - 1))
  rw [totient, Nat.mul_div_cancel_left _ primeExp.pos] at wieferich
  by_cases cube : exponent = 3
  · rw [cube] at divides wieferich sieve reduced
    exact cubes offset increment (base ^ quotient) prime large posInc lessInc factorialOne
      divides wieferich sieve reduced
  · obtain ⟨half, halfEq⟩ := oddExp
    have minimum := primeExp.two_le
    exact higher offset increment (base ^ quotient) exponent prime large posInc lessInc
      factorialOne primeExp (by omega) small divides wieferich sieve reduced

end OMA.R_mse_3587363_R1_H2_R1_H1_R1_H2_R1
