import OMAReductions.R_mo_273976_R1
import Mathlib

-- Reduction mo-273976.R1.H2.R2 of step mo-273976.R1.H2
-- Credit: @ordinarybob
-- uses note #534735

namespace OMA.R_mo_273976_R1_H2_R2

def H1 : Prop := ∀ exp divisor factor : ℕ, exp.Prime → divisor.Prime → factor.Prime →
    divisor < factor → divisor ∣ 2 ^ exp - 1 → factor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    ¬ (divisor ∣ factor - 1 ∨ (factor ^ 2 ∣ 2 ^ exp - 1 ∧ divisor ∣ factor + 1))

def H2 : Prop := ∀ exp divisor factor : ℕ, exp.Prime → divisor.Prime → factor.Prime →
    divisor ≠ factor → divisor ∣ 2 ^ exp - 1 →
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 →
    factor ^ 3 ∣ 2 ^ (factor - 1) - 1 →
    3 ≤ orderOf (factor : ZMod divisor) →
    ¬ factor ^ orderOf (factor : ZMod divisor) ∣ 2 ^ exp - 1

lemma residue {modulus base degree : ℕ} (positive : 0 < base) :
    modulus ∣ base ^ degree - 1 ↔ (base : ZMod modulus) ^ degree = 1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow degree base positive), ← ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

lemma period {exp factor : ℕ} (primeExp : exp.Prime) (primeFactor : factor.Prime)
    (divides : factor ∣ 2 ^ exp - 1) : exp ∣ factor - 1 := by
  letI : Fact factor.Prime := ⟨primeFactor⟩
  have unity : (2 : ZMod factor) ^ exp = 1 := (residue (by decide : 0 < 2)).mp divides
  have nonzero : (2 : ZMod factor) ≠ 0 := by
    intro zero
    rw [zero, zero_pow primeExp.ne_zero] at unity
    exact zero_ne_one unity
  have notOne : (2 : ZMod factor) ≠ 1 := by
    intro equal
    apply one_ne_zero (α := ZMod factor)
    linear_combination equal
  have order := (Nat.dvd_prime primeExp).mp (orderOf_dvd_of_pow_eq_one unity)
  rw [← order.resolve_left (fun one => notOne (orderOf_eq_one_iff.mp one))]
  exact ZMod.orderOf_dvd_card_sub_one nonzero

lemma factor_ne_two {exp factor : ℕ} (primeExp : exp.Prime) (divides : factor ∣ 2 ^ exp - 1) :
    factor ≠ 2 := by
  rintro rfl
  have evenPow := dvd_pow_self 2 primeExp.ne_zero
  have positive : 0 < 2 ^ exp := pow_pos (by decide) _
  omega

lemma collision_bound {exp divisor factor degree : ℕ} (primeExp : exp.Prime)
    (primeDiv : divisor.Prime) (primeFactor : factor.Prime) (distinct : divisor ≠ factor)
    (divides : divisor ∣ 2 ^ exp - 1) (pos : 0 < degree)
    (factorPow : factor ^ degree ∣ 2 ^ exp - 1) (hit : divisor ∣ factor ^ degree - 1) :
    divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 := by
  have factorDiv := (dvd_pow_self factor pos.ne').trans factorPow
  have expOdd : exp ≠ 2 := by
    rintro rfl
    change divisor ∣ 3 at divides
    change factor ∣ 3 at factorDiv
    exact distinct (((Nat.prime_dvd_prime_iff_eq primeDiv Nat.prime_three).mp divides).trans
      ((Nat.prime_dvd_prime_iff_eq primeFactor Nat.prime_three).mp factorDiv).symm)
  have divisorOdd := factor_ne_two primeExp divides
  have factorOdd := primeFactor.odd_of_ne_two (factor_ne_two primeExp factorDiv)
  have powOdd : Odd (factor ^ degree) := (Nat.odd_pow_iff pos.ne').mpr factorOdd
  have twoDiv := (Nat.Odd.sub_odd powOdd (by decide : Odd 1)).two_dvd
  have expDiv := (period primeExp primeFactor factorDiv).trans (Nat.sub_one_dvd_pow_sub_one factor degree)
  have step := ((Nat.coprime_primes Nat.prime_two primeExp).mpr expOdd.symm).mul_dvd_of_dvd_of_dvd twoDiv expDiv
  have divLt : exp < divisor := by
    have := primeDiv.one_lt
    have := Nat.le_of_dvd (show 0 < divisor - 1 by omega) (period primeExp primeDiv divides)
    omega
  have coprime : Nat.Coprime (2 * exp) divisor := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes Nat.prime_two primeDiv).mpr divisorOdd.symm,
     (Nat.coprime_primes primeExp primeDiv).mpr divLt.ne⟩
  have stepDiv := coprime.mul_dvd_of_dvd_of_dvd step hit
  have powBig : 1 < factor ^ degree := one_lt_pow' primeFactor.one_lt pos.ne'
  have smaller := Nat.le_of_dvd (show 0 < factor ^ degree - 1 by omega) stepDiv
  have combined := ((Nat.coprime_pow_right_iff pos divisor factor).mpr
    ((Nat.coprime_primes primeDiv primeFactor).mpr distinct)).mul_dvd_of_dvd_of_dvd divides factorPow
  have large : 1 < 2 ^ exp := one_lt_pow' (by decide) primeExp.ne_zero
  exact (Nat.mul_le_mul_left divisor (by omega : 2 * exp * divisor + 1 ≤ factor ^ degree)).trans
    (Nat.le_of_dvd (by omega) combined)

theorem main : H1 → H2 → OMA.R_mo_273976_R1.H2 := by
  intro signed higher exp divisor factor degree primeExp primeDiv primeFactor distinct divides pos factorPow hit
  letI : Fact divisor.Prime := ⟨primeDiv⟩
  have factorDiv := (dvd_pow_self factor pos.ne').trans factorPow
  have bound := collision_bound primeExp primeDiv primeFactor distinct divides pos factorPow hit
  let order := orderOf (factor : ZMod divisor)
  have ordDiv : order ∣ degree := orderOf_dvd_of_pow_eq_one ((residue primeFactor.pos).mp hit)
  have ordPos : 0 < order := Nat.pos_of_dvd_of_pos ordDiv pos
  have minimal := (pow_dvd_pow factor (Nat.le_of_dvd pos ordDiv)).trans factorPow
  have powerEq : (factor : ZMod divisor) ^ order = 1 := pow_orderOf_eq_one _
  by_cases first : order = 1
  · rw [first, pow_one] at powerEq
    have fromFirst : divisor ∣ factor - 1 := by
      simpa using (residue (degree := 1) primeFactor.pos).mpr (by simpa using powerEq)
    have big := primeFactor.one_lt
    have less := Nat.le_of_dvd (show 0 < factor - 1 by omega) fromFirst
    exact signed exp divisor factor primeExp primeDiv primeFactor (by omega) divides factorDiv bound (.inl fromFirst)
  by_cases second : order = 2
  · rw [second] at powerEq minimal
    have negOne := (sq_eq_one_iff.mp powerEq).resolve_left (fun same => first (orderOf_eq_one_iff.mpr same))
    have plus : divisor ∣ factor + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [negOne]; ring)
    have small := Nat.le_of_dvd (show 0 < factor + 1 by omega) plus
    have oddDiv := Nat.odd_iff.mp (primeDiv.odd_of_ne_two (factor_ne_two primeExp divides))
    have oddFac := Nat.odd_iff.mp (primeFactor.odd_of_ne_two (factor_ne_two primeExp factorDiv))
    exact signed exp divisor factor primeExp primeDiv primeFactor (by omega) divides factorDiv bound (.inr ⟨minimal, plus⟩)
  have atLeast : 3 ≤ order := by omega
  have cube := (pow_dvd_pow factor atLeast).trans minimal
  have lift := cube.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (period primeExp primeFactor factorDiv))
  exact higher exp divisor factor primeExp primeDiv primeFactor distinct divides bound lift atLeast minimal

end OMA.R_mo_273976_R1_H2_R2
