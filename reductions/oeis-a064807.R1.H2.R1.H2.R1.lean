import OMAReductions.R_oeis_a064807_R1_H2_R1

namespace OMA.R_oeis_a064807_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

def H1 : Prop := ∀ core scale : ℕ, 0 < core → Odd core →
  (core % 9 = 2 ∨ core % 9 = 4) → sigma 1 core ≠ 2 * scale * core

def H2 : Prop := ∀ core scale : ℕ, 0 < core → Odd core → core % 9 = 2 →
  7 ∣ core → ¬ 7 ∣ scale → 7 * sigma 1 core ≠ 12 * scale * core

theorem sigma_three {number : ℕ} (residue : number % 3 = 2) : 3 ∣ sigma 1 number := by
  have multiply : ∀ left right : ZMod 3, left * right = 2 → left + right = 0 := by decide
  have cast : (number : ZMod 3) = 2 :=
    (ZMod.natCast_eq_natCast_iff number 2 3).mpr (show number % 3 = 2 % 3 from residue)
  have pairs : 3 ∣ ∑ divisor ∈ number.divisors, (divisor + number / divisor) := by
    apply Finset.dvd_sum
    intro divisor member
    have divides := (Nat.mem_divisors.mp member).1
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    apply multiply
    rw [← Nat.cast_mul, Nat.mul_div_cancel' divides, cast]
  rw [Finset.sum_add_distrib, Nat.sum_div_divisors number (fun value : ℕ => value)] at pairs
  rw [ArithmeticFunction.sigma_one_apply]
  omega

theorem sigma_small_two {core : ℕ} (oddCore : Odd core) :
    sigma 1 (2 * core) = 3 * sigma 1 core ∧ sigma 1 (4 * core) = 7 * sigma 1 core := by
  have coprime := Nat.prime_two.coprime_iff_not_dvd.mpr oddCore.not_two_dvd_nat
  have four : Nat.Coprime 4 core := coprime.pow_left 2
  constructor
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime coprime, show sigma 1 2 = 3 by decide]
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime four, show sigma 1 4 = 7 by decide]

theorem obstruction {number index : ℕ} (positive : 0 < number) (evenNumber : Even number)
    (equation : sigma 1 number = index * number)
    (bad : (number % 9 = 4 ∧ ¬ 4 ∣ number) ∨ (number % 9 = 8 ∧ ¬ 8 ∣ number)) :
    3 ∣ index ∧
    ((∃ core scale : ℕ, 0 < core ∧ Odd core ∧ (core % 9 = 2 ∨ core % 9 = 4) ∧
      sigma 1 core = 2 * scale * core) ∨
    (∃ core scale : ℕ, 0 < core ∧ Odd core ∧ core % 9 = 2 ∧ 7 ∣ core ∧ ¬ 7 ∣ scale ∧
      7 * sigma 1 core = 12 * scale * core)) := by
  have notThree : ¬ 3 ∣ number := by rcases bad with ⟨residue, _⟩ | ⟨residue, _⟩ <;> omega
  by_cases isFour : 4 ∣ number
  · obtain ⟨core, representation⟩ := isFour
    have casesEight : number % 9 = 8 ∧ ¬ 8 ∣ number := bad.resolve_left (fun four => four.2 ⟨core, representation⟩)
    have oddCore : Odd core := Nat.odd_iff.mpr (by omega)
    have residue : core % 9 = 2 := by omega
    have corePos : 0 < core := by omega
    have localEq : 7 * sigma 1 core = index * number := by
      rw [← (sigma_small_two oddCore).2, ← representation, equation]
    have divisor : 3 ∣ index := (Nat.prime_three.dvd_mul.mp
      (localEq ▸ dvd_mul_of_dvd_right (sigma_three (show core % 3 = 2 by omega)) 7)).resolve_right notThree
    refine ⟨divisor, ?_⟩
    obtain ⟨scale, indexEq⟩ := divisor
    have normalized : 7 * sigma 1 core = 12 * scale * core := by
      rw [localEq, indexEq, representation]; ring
    by_cases seven : 7 ∣ scale
    · obtain ⟨multiple, factor⟩ := seven
      left
      refine ⟨core, 6 * multiple, corePos, oddCore, Or.inl residue, ?_⟩
      rw [factor] at normalized
      nlinarith only [normalized]
    · right
      have primeSeven : Nat.Prime 7 := by decide
      have product : 7 ∣ 12 * scale * core := normalized ▸ dvd_mul_right 7 _
      have inCore := (primeSeven.dvd_mul.mp product).resolve_left (fun inLeft =>
        seven ((primeSeven.dvd_mul.mp inLeft).resolve_left (by decide)))
      exact ⟨core, scale, corePos, oddCore, residue, inCore, seven, normalized⟩
  · obtain ⟨core, halfEq⟩ := evenNumber
    have representation : number = 2 * core := by omega
    have corePos : 0 < core := by omega
    have oddCore : Odd core := Nat.odd_iff.mpr (by omega)
    have residue : core % 9 = 2 ∨ core % 9 = 4 := by rcases bad with ⟨four, _⟩ | ⟨eight, _⟩ <;> omega
    have localEq : 3 * sigma 1 core = index * number := by
      rw [← (sigma_small_two oddCore).1, ← representation, equation]
    have divisor : 3 ∣ index := (Nat.prime_three.dvd_mul.mp (localEq ▸ dvd_mul_right 3 _)).resolve_right notThree
    refine ⟨divisor, Or.inl ?_⟩
    obtain ⟨scale, indexEq⟩ := divisor
    refine ⟨core, scale, corePos, oddCore, residue, ?_⟩
    rw [indexEq, representation] at localEq
    nlinarith only [localEq]

theorem root_four_forces_index_nine {number index : ℕ} (evenNumber : Even number)
    (equation : sigma 1 number = index * number) (residue : number % 9 = 4)
    (absent : ¬ 4 ∣ number) : 9 ∣ index := by
  obtain ⟨core, halfEq⟩ := evenNumber
  have representation : number = 2 * core := by omega
  have oddCore : Odd core := Nat.odd_iff.mpr (by omega)
  obtain ⟨scale, localEq⟩ := sigma_three (show core % 3 = 2 by omega)
  have nine : 9 ∣ sigma 1 number := ⟨scale, by rw [representation, (sigma_small_two oddCore).1, localEq]; ring⟩
  have modZero := Nat.mod_eq_zero_of_dvd (equation ▸ nine : 9 ∣ index * number)
  rw [Nat.mul_mod, residue] at modZero
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

theorem for_multiplier_not_divisible_by_three {number index : ℕ} (positive : 0 < number)
    (evenNumber : Even number) (equation : sigma 1 number = index * number) (coprime : ¬ 3 ∣ index) :
    (number % 9 = 4 → 4 ∣ number) ∧ (number % 9 = 8 → 8 ∣ number) := by
  constructor <;> intro residue <;> by_contra absent
  · exact coprime (obstruction positive evenNumber equation (Or.inl ⟨residue, absent⟩)).1
  · exact coprime (obstruction positive evenNumber equation (Or.inr ⟨residue, absent⟩)).1

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H2_R1.H2 := by
  intro oddInteger oddFraction number positive divides evenNumber _ _
  obtain ⟨index, divisible⟩ := divides
  have equation : sigma 1 number = index * number := by simpa [Nat.mul_comm] using divisible
  have impossible : ¬ ((number % 9 = 4 ∧ ¬ 4 ∣ number) ∨ (number % 9 = 8 ∧ ¬ 8 ∣ number)) := by
    intro bad
    rcases (obstruction positive evenNumber equation bad).2 with
      ⟨core, scale, corePos, oddCore, residue, equal⟩ | ⟨core, scale, corePos, oddCore, residue, seven, primitive, equal⟩
    · exact oddInteger core scale corePos oddCore residue equal
    · exact oddFraction core scale corePos oddCore residue seven primitive equal
  constructor <;> intro residue <;> by_contra absent
  · exact impossible (Or.inl ⟨residue, absent⟩)
  · exact impossible (Or.inr ⟨residue, absent⟩)

theorem local_prime_support {number divisor : ℕ} (positive : 0 < number)
    (multiple : number ∣ sigma 1 number) (prime : divisor.Prime) (factor : divisor ∣ number) :
    divisor ∣ sigma 1 (number / divisor ^ number.factorization divisor) := by
  let degree := number.factorization divisor
  let core := number / divisor ^ degree
  have product : divisor ^ degree * core = number := Nat.ordProj_mul_ordCompl_eq_self number divisor
  have coprime : (divisor ^ degree).Coprime core := (Nat.coprime_ordCompl prime positive.ne').pow_left degree
  have sigmaProduct : sigma 1 number = sigma 1 (divisor ^ degree) * sigma 1 core := by
    calc
      sigma 1 number = sigma 1 (divisor ^ degree * core) := congrArg (sigma 1) product.symm
      _ = _ := ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime coprime
  have noPrime : ¬ divisor ∣ sigma 1 (divisor ^ degree) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow prime, Finset.sum_range_succ', pow_zero]
    have hasFactor : divisor ∣ ∑ index ∈ Finset.range degree, divisor ^ (index + 1) :=
      Finset.dvd_sum (fun index _ => dvd_pow_self divisor (Nat.succ_ne_zero index))
    intro divides
    have small := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right hasFactor).mp divides)
    have large := prime.two_le
    omega
  have divides := factor.trans multiple
  rw [sigmaProduct] at divides
  exact (prime.dvd_mul.mp divides).resolve_left noPrime

theorem property_for_triple (target : OMA.R_oeis_a064807_R1_H2_R1.H2) {number scale : ℕ}
    (positive : 0 < number) (evenNumber : Even number) (equation : sigma 1 number = number * (3 * scale)) :
    (number % 9 = 4 → 4 ∣ number) ∧ (number % 9 = 8 → 8 ∣ number) := by
  have multiple : number ∣ sigma 1 number := ⟨3 * scale, equation⟩
  have notPerfect : sigma 1 number ≠ 2 * number := by
    intro perfect
    have same : number * (3 * scale) = number * 2 := equation.symm.trans (by rw [perfect, Nat.mul_comm])
    have impossible := Nat.eq_of_mul_eq_mul_left positive same
    omega
  exact target number positive multiple evenNumber notPerfect (fun _ prime factor => local_prime_support positive multiple prime factor)

theorem converse (target : OMA.R_oeis_a064807_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro core scale positive oddCore residue equation
    have combined : sigma 1 (2 * core) = (2 * core) * (3 * scale) := by
      rw [(sigma_small_two oddCore).1, equation]; ring
    obtain ⟨four, eight⟩ := property_for_triple target (by omega) ⟨core, by ring⟩ combined
    have parity := oddCore.not_two_dvd_nat
    rcases residue with residue | residue
    · have divides := four (by omega)
      omega
    · have divides := eight (by omega)
      omega
  · intro core scale positive oddCore residue _ _ equation
    have combined : sigma 1 (4 * core) = (4 * core) * (3 * scale) := by
      rw [(sigma_small_two oddCore).2, equation]; ring
    have divides := (property_for_triple target (by omega) ⟨2 * core, by ring⟩ combined).2 (by omega)
    have parity := oddCore.not_two_dvd_nat
    omega

end OMA.R_oeis_a064807_R1_H2_R1_H2_R1
