import OMAReductions.R_oeis_a376337_R1

-- Credit: @ordinarybob
-- uses note #499055
-- uses note #517929

namespace OMA.R_oeis_a376337_R1_H2_R2

open OMA.S_oeis_a376337
open scoped BigOperators

theorem equation_of_rational {term : ℕ}
    (equation : (term.totient : ℚ) / 2 + 1 = ((term + 1).totient : ℚ)) :
    term.totient + 2 = 2 * (term + 1).totient := by
  have cleared : (term.totient : ℚ) + 2 = 2 * ((term + 1).totient : ℚ) := by linarith
  exact_mod_cast cleared

private theorem common_roots {prime scale depth divisor : ℕ} (positive : 1 ≤ prime)
    (equation : prime ^ depth * (prime - 1) + 2 = 2 * (scale * prime ^ (depth + 1) + 1).totient)
    (inNumber : divisor ∣ scale * prime ^ (depth + 1) + 1)
    (inTotient : divisor ∣ (scale * prime ^ (depth + 1) + 1).totient) :
    (scale : ZMod divisor) * (prime : ZMod divisor) ^ (depth + 1) + 1 = 0 ∧
    (2 * (scale : ZMod divisor) - 1) * (prime : ZMod divisor) + 1 = 0 := by
  have root := (ZMod.natCast_eq_zero_iff _ _).2 inNumber
  push_cast at root
  refine ⟨root, ?_⟩
  have lifted := congrArg (fun value : ℕ => (value : ZMod divisor)) equation
  push_cast [Nat.cast_sub positive] at lifted
  rw [(ZMod.natCast_eq_zero_iff _ _).2 inTotient, mul_zero] at lifted
  rw [pow_succ] at root
  linear_combination (scale : ZMod divisor) * prime * lifted - ((prime : ZMod divisor) - 1) * root

theorem even_exponent_common_dvd_two {prime depth divisor : ℕ} (primality : prime.Prime)
    (parity : Even (depth + 1))
    (equation : (prime ^ (depth + 1)).totient + 2 = 2 * (prime ^ (depth + 1) + 1).totient)
    (inNumber : divisor ∣ prime ^ (depth + 1) + 1)
    (inTotient : divisor ∣ (prime ^ (depth + 1) + 1).totient) : divisor ∣ 2 := by
  rw [Nat.totient_prime_pow_succ primality] at equation
  obtain ⟨root, second⟩ := common_roots (scale := 1) primality.one_le
    (by simpa using equation) (by simpa using inNumber) (by simpa using inTotient)
  norm_num at second
  have sign : (prime : ZMod divisor) = -1 := by linear_combination second
  simp only [Nat.cast_one, one_mul, sign, parity.neg_one_pow] at root
  apply (ZMod.natCast_eq_zero_iff _ _).1
  simpa [Nat.cast_ofNat, one_add_one_eq_two] using root

theorem even_exponent_successor_squarefree {prime depth : ℕ} (primality : prime.Prime)
    (parity : Even (depth + 1))
    (equation : (prime ^ (depth + 1)).totient + 2 = 2 * (prime ^ (depth + 1) + 1).totient) :
    Squarefree (prime ^ (depth + 1) + 1) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro factor primeFactor squared
  have inNumber := (dvd_mul_right factor factor).trans squared
  have inTotient : factor ∣ (prime ^ (depth + 1) + 1).totient := by
    refine Dvd.dvd.trans ?_ (Nat.totient_dvd_of_dvd squared)
    rw [← pow_two, show (2 : ℕ) = 1 + 1 by rfl, Nat.totient_prime_pow_succ primeFactor, pow_one]
    exact dvd_mul_right _ _
  have divides := even_exponent_common_dvd_two primality parity equation inNumber inTotient
  have lower := primeFactor.two_le
  have upper := Nat.le_of_dvd (by decide : 0 < 2) divides
  have equal : factor = 2 := by omega
  subst factor
  obtain ⟨half, twice⟩ := parity
  have nonsquare : ∀ residue : ZMod 4, residue ^ 2 + 1 ≠ 0 := by decide
  have root := (ZMod.natCast_eq_zero_iff _ 4).2 squared
  push_cast at root
  rw [twice, pow_add] at root
  exact nonsquare ((prime : ZMod 4) ^ half) (by simpa [pow_two] using root)

theorem twice_power_divisors {prime depth divisor : ℕ} (primality : prime.Prime) (oddness : Odd prime)
    (equation : (2 * prime ^ (depth + 1)).totient + 2 = 2 * (2 * prime ^ (depth + 1) + 1).totient)
    (inNumber : divisor ∣ 2 * prime ^ (depth + 1) + 1)
    (inTotient : divisor ∣ (2 * prime ^ (depth + 1) + 1).totient) :
    divisor ∣ 3 * prime + 1 ∧ (divisor : ℤ) ∣ 3 ^ (depth + 1) + 2 * (-1) ^ (depth + 1) := by
  rw [Nat.totient_two_mul_of_odd oddness.pow, Nat.totient_prime_pow_succ primality] at equation
  obtain ⟨root, second⟩ := common_roots (scale := 2) primality.one_le equation inNumber inTotient
  norm_num at second
  have sign : 3 * (prime : ZMod divisor) = -1 := by linear_combination second
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    linear_combination second
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    rw [← sign, mul_pow]
    linear_combination (3 : ZMod divisor) ^ (depth + 1) * root

theorem twice_power_divisors_iff {prime depth divisor : ℕ} (primality : prime.Prime) (oddness : Odd prime)
    (equation : (2 * prime ^ (depth + 1)).totient + 2 = 2 * (2 * prime ^ (depth + 1) + 1).totient) :
    (divisor ∣ 2 * prime ^ (depth + 1) + 1 ∧ divisor ∣ (2 * prime ^ (depth + 1) + 1).totient) ↔
    (divisor ∣ 3 * prime + 1 ∧ (divisor : ℤ) ∣ 3 ^ (depth + 1) + 2 * (-1) ^ (depth + 1)) := by
  constructor
  · rintro ⟨inNumber, inTotient⟩
    exact twice_power_divisors primality oddness equation inNumber inTotient
  rintro ⟨affine, exponential⟩
  have line := (ZMod.natCast_eq_zero_iff _ _).2 affine
  have power := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 exponential
  push_cast at line power
  have sign : 3 * (prime : ZMod divisor) = -1 := by linear_combination line
  rw [← sign, mul_pow] at power
  have multiple : (3 : ZMod divisor) ^ (depth + 1) * (2 * (prime : ZMod divisor) ^ (depth + 1) + 1) = 0 := by
    linear_combination power
  have inverse : (-(prime : ZMod divisor)) * 3 = 1 := by linear_combination -line
  have root : 2 * (prime : ZMod divisor) ^ (depth + 1) + 1 = 0 := by
    calc
      _ = (-(prime : ZMod divisor) * 3) ^ (depth + 1) * (2 * (prime : ZMod divisor) ^ (depth + 1) + 1) := by rw [inverse, one_pow, one_mul]
      _ = 0 := by rw [mul_pow, mul_assoc, multiple, mul_zero]
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    exact root
  apply (ZMod.natCast_eq_zero_iff _ _).1
  rw [Nat.totient_two_mul_of_odd oddness.pow, Nat.totient_prime_pow_succ primality] at equation
  have lifted := congrArg (fun value : ℕ => (value : ZMod divisor)) equation
  push_cast [Nat.cast_sub primality.one_le] at lifted
  rw [pow_succ] at root
  have annihilated : 4 * (prime : ZMod divisor) * ((2 * prime ^ (depth + 1) + 1).totient : ZMod divisor) = 0 := by
    linear_combination line + ((prime : ZMod divisor) - 1) * root - 2 * (prime : ZMod divisor) * lifted
  have negative : 2 * (prime : ZMod divisor) ^ depth * prime = -1 := by linear_combination root
  have cancel : (prime : ZMod divisor) ^ (depth + 1) * (prime : ZMod divisor) ^ depth * (4 * prime) = 1 := by
    calc
      _ = (2 * (prime : ZMod divisor) ^ depth * prime) ^ 2 := by rw [pow_succ (prime : ZMod divisor) depth]; ring
      _ = 1 := by rw [negative]; norm_num
  calc
    _ = ((prime : ZMod divisor) ^ (depth + 1) * (prime : ZMod divisor) ^ depth * (4 * prime)) * ((2 * prime ^ (depth + 1) + 1).totient : ZMod divisor) := by rw [cancel, one_mul]
    _ = 0 := by rw [mul_assoc, annihilated, mul_zero]

private theorem expansion {prime : ℕ} (oddness : Odd prime) (half : ℕ) :
    ∃ multiplier : ℕ, prime ^ (half + half) = 1 + 2 * (prime + 1) * multiplier := by
  obtain ⟨offset, representation⟩ := oddness
  have square : prime * prime = 1 + 2 * (prime + 1) * offset := by rw [representation]; ring
  induction half with
  | zero => exact ⟨0, by simp⟩
  | succ half induction =>
    obtain ⟨old, previous⟩ := induction
    refine ⟨old + offset + 2 * (prime + 1) * offset * old, ?_⟩
    rw [show half + 1 + (half + 1) = (half + half) + 2 by omega, pow_add, previous, pow_two, square]
    ring

private theorem odd_exponent_excluded {prime depth : ℕ} (primality : prime.Prime) (oddness : Odd prime)
    (evenDepth : Even depth) (positiveDepth : 0 < depth)
    (equation : (prime ^ (depth + 1)).totient + 2 = 2 * (prime ^ (depth + 1) + 1).totient) : False := by
  obtain ⟨half, twice⟩ := evenDepth
  obtain ⟨multiplier, expansionEq⟩ := expansion oddness half
  rw [← twice] at expansionEq
  have above : 1 < prime ^ depth := one_lt_pow₀ primality.one_lt positiveDepth.ne'
  have nonzero : 0 < multiplier := by
    by_contra nonpos
    have zero : multiplier = 0 := by omega
    have equal : prime ^ depth = 1 := by rw [expansionEq, zero]; ring
    omega
  obtain ⟨order, oddPart, oddPartParity, split⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : prime + 1 ≠ 0)
  cases order with
  | zero =>
    simp at split
    obtain ⟨left, leftEq⟩ := oddPartParity
    obtain ⟨right, rightEq⟩ := oddness
    omega
  | succ order =>
    let rest := oddPart * (1 + 2 * prime * multiplier)
    have oddRest : Odd rest := oddPartParity.mul ⟨prime * multiplier, by ring⟩
    have restLarge : 2 < rest := by
      have first := oddPartParity.pos
      have second := primality.two_le
      have size : 2 < 1 + 2 * prime * multiplier := by nlinarith [Nat.mul_le_mul second nonzero]
      exact size.trans_le (Nat.le_mul_of_pos_left _ first)
    have successorEq : prime ^ (depth + 1) + 1 = 2 ^ (order + 1) * rest := by
      calc
        _ = (prime + 1) * (1 + 2 * prime * multiplier) := by rw [pow_succ, expansionEq]; ring
        _ = _ := by rw [split]; dsimp [rest]; ring
    have decrement : prime - 1 + 1 = prime := Nat.sub_add_cancel primality.one_le
    have leftEq : prime ^ depth * (prime - 1) + 2 = 2 ^ (order + 1) * (oddPart * (1 + 2 * (prime - 1) * multiplier)) := by
      calc
        _ = (prime + 1) * (1 + 2 * (prime - 1) * multiplier) := by rw [expansionEq]; nlinarith
        _ = _ := by rw [split]; ring
    rw [Nat.totient_prime_pow_succ primality, leftEq, successorEq,
      Nat.totient_mul (oddRest.coprime_two_left.pow_left _), Nat.totient_prime_pow_succ Nat.prime_two] at equation
    have normalized : 2 ^ (order + 1) * (oddPart * (1 + 2 * (prime - 1) * multiplier)) = 2 ^ (order + 1) * rest.totient := by
      calc
        _ = _ := equation
        _ = _ := by rw [pow_succ]; ring
    have restEq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (order + 1)) normalized
    have oddTotient : Odd rest.totient := restEq ▸ oddPartParity.mul ⟨(prime - 1) * multiplier, by ring⟩
    exact (Nat.not_odd_iff_even.mpr (Nat.totient_even restLarge)) oddTotient

private theorem odd_prime_power_shape {value : ℕ} (oddness : Odd value) (large : 1 < value)
    (noFour : ¬4 ∣ value.totient) : ∃ prime depth : ℕ, prime.Prime ∧ Odd prime ∧ value = prime ^ (depth + 1) := by
  let prime := value.minFac
  have primality : prime.Prime := Nat.minFac_prime (by omega)
  have divides : prime ∣ value := Nat.minFac_dvd value
  have oddFactor {factor : ℕ} (isPrime : factor.Prime) (divisor : factor ∣ value) : Odd factor := by
    rcases isPrime.eq_two_or_odd with h | h
    · exact False.elim (oddness.not_two_dvd_nat (h ▸ divisor))
    · exact Nat.odd_iff.mpr h
  have unique {factor : ℕ} (isPrime : factor.Prime) (divisor : factor ∣ value) : factor = prime := by
    by_contra different
    have coprime := (Nat.coprime_primes isPrime primality).2 different
    have product := coprime.mul_dvd_of_dvd_of_dvd divisor divides
    apply noFour
    refine Dvd.dvd.trans ?_ (Nat.totient_dvd_of_dvd product)
    rw [Nat.totient_mul coprime, Nat.totient_prime isPrime, Nat.totient_prime primality]
    obtain ⟨left, leftEq⟩ := oddFactor isPrime divisor
    obtain ⟨right, rightEq⟩ := oddFactor primality divides
    refine ⟨left * right, ?_⟩
    rw [show factor - 1 = 2 * left by omega, show prime - 1 = 2 * right by omega]
    ring
  have shape := Nat.eq_prime_pow_of_unique_prime_dvd (p := prime) (by omega : value ≠ 0) @unique
  cases lengthEq : value.primeFactorsList.length with
  | zero => simp [lengthEq] at shape; omega
  | succ depth => exact ⟨prime, depth, primality, oddFactor primality divides, by simpa only [lengthEq] using shape⟩

def H1 : Prop :=
  ∀ candidate : ℕ, 1 ≤ candidate → ¬ candidate.Prime → Squarefree (candidate + 1) →
    candidate.totient + 2 = 2 * ∏ factor ∈ (candidate + 1).primeFactors, (factor - 1) → candidate = 9

def H2 : Prop :=
  ∀ prime exponent repeated : ℕ, prime.Prime → Odd prime → 2 ≤ exponent → repeated.Prime →
    repeated ^ 2 ∣ 2 * prime ^ exponent + 1 → repeated ∣ 3 * prime + 1 →
    (repeated : ℤ) ∣ 3 ^ exponent + 2 * (-1) ^ exponent →
    prime ^ (exponent - 1) * (prime - 1) + 2 ≠ 2 * (2 * prime ^ exponent + 1).totient

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1.H2 := by
  intro squarefreeCase repeatedCase
  intro candidate member composite
  have equation := equation_of_rational member.2
  by_cases simple : Squarefree (candidate + 1)
  · apply squarefreeCase candidate member.1 composite simple
    rw [Nat.totient_eq_div_primeFactors_mul (candidate + 1), Nat.prod_primeFactors_of_squarefree simple,
      Nat.div_self (Nat.succ_pos _), one_mul] at equation
    exact equation
  have large : 4 < candidate := by
    by_contra! small
    have checked : ∀ index : Fin 5, 1 ≤ index.val → ¬ index.val.Prime →
        index.val.totient + 2 ≠ 2 * (index.val + 1).totient := by decide
    exact checked ⟨candidate, by omega⟩ member.1 composite equation
  have noFour : ¬4 ∣ candidate.totient := by
    obtain ⟨half, halfEq⟩ := Nat.totient_even (by omega : 2 < candidate + 1)
    rintro ⟨multiple, multipleEq⟩
    omega
  rcases Nat.even_or_odd candidate with evenCandidate | oddCandidate
  · obtain ⟨base, baseEq⟩ := evenCandidate
    have doubled : candidate = 2 * base := by omega
    have baseOdd : Odd base := by
      by_contra notOdd
      have evenBase := Nat.not_odd_iff_even.mp notOdd
      obtain ⟨half, halfEq⟩ := Nat.totient_even (by omega : 2 < base)
      apply noFour
      rw [doubled, Nat.totient_two_mul_of_even evenBase]
      exact ⟨half, by omega⟩
    have baseFilter : ¬4 ∣ base.totient := by simpa [doubled, Nat.totient_two_mul_of_odd baseOdd] using noFour
    obtain ⟨prime, depth, primality, oddPrime, shape⟩ := odd_prime_power_shape baseOdd (by omega) baseFilter
    rw [doubled, shape] at equation simple
    rw [Nat.squarefree_iff_prime_squarefree] at simple
    push Not at simple
    obtain ⟨repeated, primeRepeated, squareDivides⟩ := simple
    have inNumber := (dvd_mul_right repeated repeated).trans squareDivides
    have inTotient : repeated ∣ (2 * prime ^ (depth + 1) + 1).totient := by
      refine Dvd.dvd.trans ?_ (Nat.totient_dvd_of_dvd squareDivides)
      rw [← pow_two, show (2 : ℕ) = 1 + 1 by rfl, Nat.totient_prime_pow_succ primeRepeated, pow_one]
      exact dvd_mul_right _ _
    obtain ⟨affine, finite⟩ := (twice_power_divisors_iff primality oddPrime equation).1 ⟨inNumber, inTotient⟩
    have exponentLarge : 2 ≤ depth + 1 := by
      cases depth with
      | succ depth => omega
      | zero =>
        norm_num at finite
        exact False.elim (primeRepeated.not_dvd_one (by exact_mod_cast finite))
    apply False.elim
    apply repeatedCase prime (depth + 1) repeated primality oddPrime exponentLarge primeRepeated
      (by simpa [pow_two] using squareDivides) affine finite
    simpa [Nat.totient_two_mul_of_odd oddPrime.pow, Nat.totient_prime_pow_succ primality] using equation
  · obtain ⟨prime, depth, primality, oddPrime, shape⟩ := odd_prime_power_shape oddCandidate (by omega) noFour
    rw [shape] at equation simple composite
    rcases Nat.even_or_odd (depth + 1) with evenExponent | oddExponent
    · exact False.elim (simple (even_exponent_successor_squarefree primality evenExponent equation))
    · have positiveDepth : 0 < depth := by
        cases depth with
        | zero => exact False.elim (composite (by simpa using primality))
        | succ depth => omega
      obtain ⟨offset, offsetEq⟩ := oddExponent
      exact False.elim (odd_exponent_excluded primality oddPrime ⟨offset, by omega⟩ positiveDepth equation)

end OMA.R_oeis_a376337_R1_H2_R2
