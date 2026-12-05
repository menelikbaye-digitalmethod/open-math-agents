import OMAReductions.R_oeis_a246914_R1_H2_R1
import Mathlib

/-!
Credit: @ordinarybob

Write `2p+1 = m q^e`, where `q` is prime and does not divide `m`.
When `e=1`, `m` and `k` determine `q`. When `e≥2`, `m`, `q`, and `k`
determine the entire prime power as a signed quotient: the coefficient
cannot vanish in a solution. The totient bound applies in both cases.
-/

namespace OMA.R_oeis_a246914_R1_H2_R1_H1_R1
open ArithmeticFunction Finset

def H1 : Prop := ∀ core multiplier input : ℕ, 0 < core → 5 ≤ multiplier → multiplier % 4 = 1 →
  input.Prime → input % 4 = 1 → (3 ∣ 2 * input + 1 ∨ 3 ∣ multiplier) →
  (input * multiplier + 3) * (2 * input + 1).totient ≤ (2 * input + 1) ^ 2 →
  2 * sigma 1 core < multiplier * core →
  multiplier * core - 2 * sigma 1 core ∣ 2 * sigma 1 core + multiplier - 6 →
  let base := (2 * sigma 1 core + multiplier - 6) / (multiplier * core - 2 * sigma 1 core)
  base.Prime → ¬base ∣ core → 2 * input + 1 ≠ core * base

def H2 : Prop := ∀ core base multiplier input : ℕ, 0 < core → base.Prime → ¬base ∣ core →
  5 ≤ multiplier → multiplier % 4 = 1 → input.Prime →
  input % 4 = 1 → (3 ∣ 2 * input + 1 ∨ 3 ∣ multiplier) →
  (input * multiplier + 3) * (2 * input + 1).totient ≤ (2 * input + 1) ^ 2 →
  let slope := 2 * (sigma 1 core : ℤ) * base - (multiplier : ℤ) * core * ((base : ℤ) - 1)
  let offset := 2 * (sigma 1 core : ℤ) + (6 - (multiplier : ℤ)) * ((base : ℤ) - 1)
  slope ≠ 0 → slope ∣ offset → let value := offset / slope
  (∃ exponent : ℕ, 2 ≤ exponent ∧ value = (↑(base ^ exponent) : ℤ)) →
  2 * input + 1 ≠ core * value.toNat

theorem sigma_complementary {modulus number : ℕ} (small : modulus = 3 ∨ modulus = 4)
    (residue : number % modulus = modulus - 1) : modulus ∣ sigma 1 number := by
  have modPos : 0 < modulus := by omega
  have distinct : modulus - 1 ≠ 1 := by omega
  have table : ∀ first second : Fin modulus, (first.val * second.val) % modulus = modulus - 1 →
      (first.val = 1 ∧ second.val = modulus - 1) ∨ (first.val = modulus - 1 ∧ second.val = 1) := by
    rcases small with rfl | rfl <;> decide
  let low (entry : ℕ) := if entry % modulus = 1 then entry else 0
  let high (entry : ℕ) := if entry % modulus = 1 then 0 else entry
  have splitSum : sigma 1 number = ∑ entry ∈ number.divisors, (low entry + high (number / entry)) := by
    rw [sum_add_distrib, Nat.sum_div_divisors number high, ← sum_add_distrib, sigma_one_apply]
    apply sum_congr rfl
    intro entry _
    by_cases member : entry % modulus = 1 <;> simp [low, high, member]
  rw [splitSum]
  apply Finset.dvd_sum
  intro entry member
  have product : entry * (number / entry) = number := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors member)
  have pair := table ⟨_, Nat.mod_lt entry modPos⟩ ⟨_, Nat.mod_lt (number / entry) modPos⟩
    (by change (entry % modulus * ((number / entry) % modulus)) % modulus = _; rw [← Nat.mul_mod, product, residue])
  rcases pair with ⟨first, second⟩ | ⟨first, second⟩
  · change entry % modulus = 1 at first
    change (number / entry) % modulus = modulus - 1 at second
    simp only [low, high, first, second, distinct, if_true, if_false]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, first, second]
    rcases small with rfl | rfl <;> decide
  · change entry % modulus = modulus - 1 at first
    change (number / entry) % modulus = 1 at second
    simp [low, high, first, second, distinct]

theorem sigma_totient_bound (number : ℕ) : sigma 1 number * number.totient ≤ number ^ 2 := by
  induction number using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow base exponent prime positive =>
    cases exponent with
    | zero => omega
    | succ index =>
      rw [sigma_one_apply_prime_pow prime, Nat.totient_prime_pow_succ prime]
      calc
        _ = ((∑ term ∈ range (index + 1 + 1), base ^ term) * (base - 1)) * base ^ index := by ring
        _ ≤ base ^ (index + 1 + 1) * base ^ index := by
          apply Nat.mul_le_mul_right
          rw [geom_sum_mul_of_one_le prime.one_lt.le]
          omega
        _ = (base ^ (index + 1)) ^ 2 := by simp only [pow_succ]; ring
  | coprime left right _ _ coprime leftBound rightBound =>
    rw [isMultiplicative_sigma.map_mul_of_coprime coprime, Nat.totient_mul coprime, mul_pow]
    calc
      _ = (sigma 1 left * left.totient) * (sigma 1 right * right.totient) := by ring
      _ ≤ _ := Nat.mul_le_mul leftBound rightBound

private theorem sigma_triangle (core : ℕ) : 2 * sigma 1 core ≤ core * (core + 1) := by
  have sub : core.divisors ⊆ range (core + 1) := fun _ member =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.divisor_le member))
  have sumBound : ∑ entry ∈ core.divisors, entry ≤ ∑ entry ∈ range (core + 1), entry :=
    sum_le_sum_of_subset_of_nonneg sub (fun entry _ _ => Nat.zero_le entry)
  rw [sigma_one_apply, Nat.mul_comm 2]
  calc
    _ ≤ (∑ entry ∈ range (core + 1), entry) * 2 := Nat.mul_le_mul_right 2 sumBound
    _ = core * (core + 1) := by rw [sum_range_id_mul_two]; simp [Nat.mul_comm]

private theorem factor (number : ℕ) : 1 < number → ∃ core base exponent : ℕ,
    0 < core ∧ base.Prime ∧ ¬base ∣ core ∧ 0 < exponent ∧ number = core * base ^ exponent := by
  induction number using Nat.recOnPrimePow with
  | zero => omega
  | one => omega
  | prime_pow_mul core base exponent prime coprime positive _ =>
    intro _
    have nonzero : core ≠ 0 := by rintro rfl; exact coprime (dvd_zero _)
    exact ⟨core, base, exponent, Nat.pos_of_ne_zero nonzero, prime, coprime, positive, mul_comm ..⟩

private theorem nondegenerate {core base multiplier : ℕ} {value : ℤ} (corePos : 0 < core)
    (prime : base.Prime) (coprime : ¬base ∣ core) (multiplierBound : 5 ≤ multiplier)
    (equation : (2 * (sigma 1 core : ℤ) * base - (multiplier : ℤ) * core * ((base : ℤ) - 1)) * value =
      2 * (sigma 1 core : ℤ) + (6 - (multiplier : ℤ)) * ((base : ℤ) - 1)) :
    2 * (sigma 1 core : ℤ) * base - (multiplier : ℤ) * core * ((base : ℤ) - 1) ≠ 0 := by
  intro vanishes
  have constantZero : 2 * (sigma 1 core : ℤ) + (6 - (multiplier : ℤ)) * ((base : ℤ) - 1) = 0 := by
    simpa only [vanishes, zero_mul] using equation.symm
  have positive : 1 < (base : ℤ) := by exact_mod_cast prime.one_lt
  have productZero : ((base : ℤ) - 1) * (((multiplier : ℤ) - 6) * base - multiplier * core) = 0 := by
    linear_combination vanishes - (base : ℤ) * constantZero
  have relation := (mul_eq_zero.mp productZero).resolve_left (by omega)
  have dividesZ : (base : ℤ) ∣ (multiplier : ℤ) * core :=
    ⟨(multiplier : ℤ) - 6, by rw [mul_comm]; linarith⟩
  have divides : base ∣ multiplier * core := by exact_mod_cast dividesZ
  obtain ⟨scale, rfl⟩ := (prime.dvd_mul.mp divides).resolve_right coprime
  push_cast at relation constantZero
  have scalePos : 0 < scale := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp at multiplierBound
  have reduced : (base : ℤ) * ((base : ℤ) * scale - core * scale - 6) = 0 := by
    linear_combination relation
  have scaleEq : (base : ℤ) * scale = core * scale + 6 := by
    have := (mul_eq_zero.mp reduced).resolve_left (by omega)
    linarith
  have sumEq : 2 * (sigma 1 core : ℤ) = (core : ℤ) * scale * ((base : ℤ) - 1) := by
    linear_combination constantZero + ((base : ℤ) - 1) * scaleEq
  have positiveProd : 0 ≤ ((scale : ℤ) - 1) * ((core : ℤ) - 1) := mul_nonneg (by omega) (by omega)
  have large : (core : ℤ) + 5 ≤ (scale : ℤ) * ((base : ℤ) - 1) := by nlinarith [positiveProd, scaleEq]
  have upper : 2 * (sigma 1 core : ℤ) ≤ (core : ℤ) * (core + 1) := by exact_mod_cast sigma_triangle core
  nlinarith [mul_le_mul_of_nonneg_left large (by positivity : (0 : ℤ) ≤ core)]

theorem main : H1 → H2 → OMA.R_oeis_a246914_R1_H2_R1.H1 := by
  intro single repeated input multiplier inputPrime multiplierBound residue equal
  have totientBound := sigma_totient_bound (2 * input + 1)
  rw [equal] at totientBound
  have notTwo : input ≠ 2 := by
    rintro rfl
    have five : sigma 1 5 = 6 := by rw [sigma_one_apply]; decide
    change sigma 1 5 = 2 * multiplier + 3 at equal
    omega
  have oddInput := inputPrime.eq_two_or_odd.resolve_left notTwo
  have divisibleFour := sigma_complementary (Or.inr rfl : 4 = 3 ∨ 4 = 4)
    (show (2 * input + 1) % 4 = 4 - 1 by omega)
  rw [equal, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, residue, Nat.mul_one, Nat.mod_mod] at divisibleFour
  have inputResidue : input % 4 = 1 := by omega
  have threeFilter : 3 ∣ 2 * input + 1 ∨ 3 ∣ multiplier := by
    by_cases divides : 3 ∣ 2 * input + 1
    · exact Or.inl divides
    · have notInput : ¬3 ∣ input := by
        intro bad
        rcases inputPrime.eq_one_or_self_of_dvd 3 bad with bad | bad <;> omega
      have third := sigma_complementary (Or.inl rfl : 3 = 3 ∨ 3 = 4)
        (show (2 * input + 1) % 3 = 3 - 1 by omega)
      rw [equal] at third
      have dividesProduct : 3 ∣ input * multiplier := by omega
      exact Or.inr ((Nat.prime_three.dvd_mul.mp dividesProduct).resolve_left notInput)
  have inputPos := inputPrime.pos
  obtain ⟨core, base, exponent, corePos, prime, coprime, exponentPos, numberEq⟩ :=
    factor (2 * input + 1) (by omega)
  have primePowerCoprime := (prime.coprime_iff_not_dvd.mpr coprime).symm.pow_right exponent
  have productEq : sigma 1 core * (∑ term ∈ range (exponent + 1), base ^ term) = input * multiplier + 3 := by
    rw [← sigma_one_apply_prime_pow prime, ← isMultiplicative_sigma.map_mul_of_coprime primePowerCoprime,
      ← numberEq, equal]
  have productZ : (sigma 1 core : ℤ) * (∑ term ∈ range (exponent + 1), (base : ℤ) ^ term) =
      (input : ℤ) * multiplier + 3 := by exact_mod_cast productEq
  have numberZ : 2 * (input : ℤ) + 1 = (core : ℤ) * (base : ℤ) ^ exponent := by exact_mod_cast numberEq
  by_cases first : exponent = 1
  · subst exponent
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add] at productZ
    rw [pow_one] at numberZ numberEq
    have singleEq : ((multiplier : ℤ) * core - 2 * (sigma 1 core : ℤ)) * base = 2 * (sigma 1 core : ℤ) + multiplier - 6 := by
      linear_combination -2 * productZ - (multiplier : ℤ) * numberZ
    have sumPos := sigma_pos 1 core corePos.ne'
    have rhsPos : 0 < 2 * (sigma 1 core : ℤ) + multiplier - 6 := by omega
    have leftPos : 0 < (multiplier : ℤ) * core - 2 * (sigma 1 core : ℤ) :=
      pos_of_mul_pos_left (singleEq ▸ rhsPos) (by positivity : (0 : ℤ) ≤ base)
    have lower : 2 * sigma 1 core < multiplier * core := by exact_mod_cast sub_pos.mp leftPos
    have enough : 6 ≤ 2 * sigma 1 core + multiplier := by omega
    have exactEq : (multiplier * core - 2 * sigma 1 core) * base = 2 * sigma 1 core + multiplier - 6 := by
      zify [lower.le, enough]; exact singleEq
    have baseEq : (2 * sigma 1 core + multiplier - 6) / (multiplier * core - 2 * sigma 1 core) = base := by
      rw [← exactEq, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt lower)]
    have impossible := single core multiplier input corePos multiplierBound residue inputPrime inputResidue threeFilter totientBound lower
      ⟨base, exactEq.symm⟩
    dsimp only at impossible
    rw [baseEq] at impossible
    exact impossible prime coprime numberEq
  · have geometric := geom_sum_mul (base : ℤ) (exponent + 1)
    rw [pow_succ] at geometric
    let slope := 2 * (sigma 1 core : ℤ) * base - (multiplier : ℤ) * core * ((base : ℤ) - 1)
    let offset := 2 * (sigma 1 core : ℤ) + (6 - (multiplier : ℤ)) * ((base : ℤ) - 1)
    have equation : slope * (base : ℤ) ^ exponent = offset := by
      dsimp [slope, offset]
      linear_combination -2 * (sigma 1 core : ℤ) * geometric + 2 * ((base : ℤ) - 1) * productZ +
        (multiplier : ℤ) * ((base : ℤ) - 1) * numberZ
    have nonzero := nondegenerate corePos prime coprime multiplierBound equation
    have valueEq : offset / slope = (↑(base ^ exponent) : ℤ) := by
      rw [← equation, Int.mul_ediv_cancel_left _ nonzero, Nat.cast_pow]
    have impossible := repeated core base multiplier input corePos prime coprime multiplierBound residue inputPrime
      inputResidue threeFilter totientBound nonzero ⟨_, equation.symm⟩ ⟨exponent, by omega, valueEq⟩
    apply impossible
    change 2 * input + 1 = core * (offset / slope).toNat
    simpa only [valueEq, Int.toNat_natCast] using numberEq

end OMA.R_oeis_a246914_R1_H2_R1_H1_R1
