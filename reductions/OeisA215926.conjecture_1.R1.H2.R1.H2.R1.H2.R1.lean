import OMAReductions.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Completing an almost-perfect number by its largest odd prime power

Credit: @ordinarybob. Delete the entire largest prime power from the odd part,
leaving the square cofactor `s`. Write `A = 2^(a+1)`, `L = A*s` and
`D = L - (A-1)*σ(s)`. The missing prime is uniquely `L/D` (integer quotient),
not a variable to search over. Its positive remainder `r = L%D` satisfies
`D = 1 + r*(1+p+...+p^(e-1))`. Conversely these arithmetic tests recover the
original divisor-sum equality. For the square and higher-even-power branches
it therefore suffices to exclude two explicit cofactor tests.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem geometricBalance (prime exponent : ℕ) :
    prime ^ exponent + (∑ index ∈ range exponent, prime ^ index) =
      1 + prime * (∑ index ∈ range exponent, prime ^ index) := by
  induction exponent with
  | zero => simp
  | succ exponent before =>
    rw [sum_range_succ, pow_succ]
    nlinarith only [before]

theorem repunitCriterion (total cost prime exponent : ℕ)
    (exponentPos : 0 < exponent) (distinct : prime ≠ total) :
    let gap := total - cost
    let units := ∑ index ∈ range exponent, prime ^ index
    1 + cost * (∑ index ∈ range (exponent + 1), prime ^ index) = total * prime ^ exponent ↔
      cost < total ∧ total / gap = prime ∧ 0 < total % gap ∧ 1 + total % gap * units = gap := by
  intro gap units
  have positive : 1 ≤ units := by
    have one := single_le_sum (f := fun index => prime ^ index) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr exponentPos : 0 ∈ range exponent)
    simpa [units] using one
  have divide (bounded : cost ≤ total) :
      (1 + cost * (units + prime ^ exponent) = total * prime ^ exponent) ↔
      (1 + total * units = gap + prime * gap * units) := by
    have parts : cost + gap = total := Nat.add_sub_of_le bounded
    have geom := congrArg (fun amount => gap * amount) (geometricBalance prime exponent)
    change gap * (prime ^ exponent + units) = gap * (1 + prime * units) at geom
    rw [← parts]
    constructor <;> intro equation <;> nlinarith only [equation, geom]
  rw [sum_range_succ]
  change (1 + cost * (units + prime ^ exponent) = total * prime ^ exponent) ↔ _
  constructor
  · intro equation
    have bounded : cost < total := by
      by_contra! ordering
      have upper := Nat.mul_le_mul_right (prime ^ exponent) ordering
      have lower := Nat.mul_le_mul_left cost (show prime ^ exponent ≤ units + prime ^ exponent by omega)
      omega
    have gapPos : 0 < gap := Nat.sub_pos_of_lt bounded
    have balance := (divide bounded.le).mp equation
    have fits : prime * gap ≤ total := by
      by_contra! beyond
      have strict := Nat.mul_lt_mul_of_pos_right beyond (show 0 < units by omega)
      omega
    have strict : prime * gap < total := by
      by_contra! reverse
      have equal := le_antisymm fits reverse
      rw [equal] at balance
      have unit : gap = 1 := by omega
      exact distinct (by simpa [unit] using equal)
    let remainder := total - prime * gap
    have parts : prime * gap + remainder = total := Nat.add_sub_of_le fits
    have identity : 1 + remainder * units = gap := by
      rw [← parts] at balance
      nlinarith only [balance]
    have small : remainder < gap := by
      have lower : remainder ≤ remainder * units := by
        simpa using Nat.mul_le_mul_left remainder positive
      omega
    have quotient : total / gap = prime := by
      have reordered : total = remainder + gap * prime := by nlinarith only [parts]
      rw [reordered, Nat.add_mul_div_left _ _ gapPos, Nat.div_eq_of_lt small, Nat.zero_add]
    have modulus : total % gap = remainder := by
      have reconstruction := Nat.mod_add_div total gap
      rw [quotient] at reconstruction
      nlinarith only [reconstruction, parts]
    exact ⟨bounded, quotient, modulus ▸ Nat.sub_pos_of_lt strict, modulus ▸ identity⟩
  · rintro ⟨bounded, quotient, _, identity⟩
    apply (divide bounded.le).mpr
    have reconstruction := Nat.mod_add_div total gap
    rw [quotient] at reconstruction
    calc
      _ = 1 + (total % gap + gap * prime) * units := by rw [reconstruction]
      _ = _ := by nlinarith only [identity]

theorem sigmaCriterion (scale cofactor prime exponent : ℕ) (isPrime : prime.Prime)
    (disjoint : prime.Coprime cofactor) (exponentPos : 0 < exponent) (different : prime ≠ scale * cofactor) :
    let total := scale * cofactor
    let cost := (scale - 1) * σ 1 cofactor
    let gap := total - cost
    1 + (scale - 1) * σ 1 (prime ^ exponent * cofactor) = scale * (prime ^ exponent * cofactor) ↔
      cost < total ∧ total / gap = prime ∧ 0 < total % gap ∧
        1 + total % gap * (∑ index ∈ range exponent, prime ^ index) = gap := by
  intro total cost gap
  rw [isMultiplicative_sigma.map_mul_of_coprime (disjoint.pow_left exponent), sigma_one_apply_prime_pow isPrime]
  convert repunitCriterion total cost prime exponent exponentPos different using 2 <;>
    dsimp only [total, cost, gap] <;> ring

theorem pairedUnits (prime half : ℕ) :
    (∑ index ∈ range (2 * half), prime ^ index) =
      (prime + 1) * ∑ index ∈ range half, (prime ^ 2) ^ index := by
  induction half with
  | zero => simp
  | succ half before =>
    rw [show 2 * (half + 1) = 2 * half + 1 + 1 by omega, sum_range_succ, sum_range_succ, before, sum_range_succ]
    rw [pow_succ, pow_mul]
    ring

def H1 : Prop :=
  ∀ a cofactor : ℕ, 1 ≤ a → Odd cofactor → IsSquare cofactor → 2 ≤ cofactor.primeFactors.card →
  let scale := 2 ^ (a + 1)
  let total := scale * cofactor
  let cost := (scale - 1) * σ 1 cofactor
  let gap := total - cost
  let prime := total / gap
  let remainder := total % gap
  cost < total → 0 < remainder → prime.Prime → scale < prime →
    (∀ divisor ∈ cofactor.primeFactors, scale < divisor ∧ divisor < prime) →
    1 + remainder * (prime + 1) ≠ gap

def H2 : Prop :=
  ∀ a cofactor : ℕ, 1 ≤ a → Odd cofactor → IsSquare cofactor → 2 ≤ cofactor.primeFactors.card →
  let scale := 2 ^ (a + 1)
  let total := scale * cofactor
  let cost := (scale - 1) * σ 1 cofactor
  let gap := total - cost
  let prime := total / gap
  let remainder := total % gap
  cost < total → 0 < remainder → prime.Prime → scale < prime →
    (∀ divisor ∈ cofactor.primeFactors, scale < divisor ∧ divisor < prime) →
    ∀ length : ℕ, 2 ≤ length →
      1 + remainder * (prime + 1) * (∑ index ∈ range length, (prime ^ 2) ^ index) ≠ gap

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1.H2 := by
  intro squareCase higherCase a number aPos numberOdd numberSquare count primeBounds _ sumEquation
  have numberNe : number ≠ 0 := by intro zero; simp [zero] at numberOdd
  have nonempty : number.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let prime := number.primeFactors.max' nonempty
  have primeMem : prime ∈ number.primeFactors := Finset.max'_mem _ _
  obtain ⟨isPrime, divides, _⟩ := Nat.mem_primeFactors.mp primeMem
  let exponent := number.factorization prime
  let cofactor := number / prime ^ exponent
  let scale := 2 ^ (a + 1)
  let total := scale * cofactor
  let cost := (scale - 1) * σ 1 cofactor
  let gap := total - cost
  have factor : prime ^ exponent * cofactor = number := Nat.ordProj_mul_ordCompl_eq_self number prime
  have cofactorDiv : cofactor ∣ number := Nat.ordCompl_dvd number prime
  have cofactorPos : 0 < cofactor := Nat.ordCompl_pos prime numberNe
  have disjoint : prime.Coprime cofactor := isPrime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl isPrime numberNe)
  have exponentPos : 0 < exponent := isPrime.factorization_pos_of_dvd numberNe divides
  have subset : cofactor.primeFactors ⊆ number.primeFactors := Nat.primeFactors_mono cofactorDiv numberNe
  have between : ∀ divisor ∈ cofactor.primeFactors, scale < divisor ∧ divisor < prime := by
    intro divisor mem
    have le : divisor ≤ prime := Finset.le_max' _ _ (subset mem)
    have ne : divisor ≠ prime := by
      intro equal
      subst divisor
      exact (Nat.not_dvd_ordCompl isPrime numberNe) (Nat.mem_primeFactors.mp mem).2.1
    exact ⟨primeBounds _ (subset mem), lt_of_le_of_ne le ne⟩
  have cofactorCount : 2 ≤ cofactor.primeFactors.card := by
    have sets : number.primeFactors = {prime} ∪ cofactor.primeFactors := calc
      _ = (prime ^ exponent * cofactor).primeFactors := congrArg Nat.primeFactors factor.symm
      _ = _ := by rw [Nat.primeFactors_mul (pow_ne_zero _ isPrime.ne_zero) cofactorPos.ne', Nat.primeFactors_prime_pow exponentPos.ne' isPrime]
    have bound := Finset.card_union_le ({prime} : Finset ℕ) cofactor.primeFactors
    rw [sets] at count
    simp only [Finset.card_singleton] at bound
    omega
  obtain ⟨root, rootEq⟩ := numberSquare
  have rootNe : root ≠ 0 := by intro zero; simp [zero] at rootEq; exact numberNe rootEq
  let half := root.factorization prime
  have twice : exponent = 2 * half := by
    change number.factorization prime = 2 * root.factorization prime
    rw [rootEq, Nat.factorization_mul rootNe rootNe]; simp [two_mul]
  have cofactorSquare : IsSquare cofactor := by
    refine ⟨root / prime ^ root.factorization prime, ?_⟩
    change ordCompl[prime] number = _
    rw [rootEq, Nat.ordCompl_mul]
  have cofactorOdd := numberOdd.of_dvd_nat cofactorDiv
  have oddPrime := numberOdd.of_dvd_nat divides
  have different : prime ≠ scale * cofactor := by
    intro equal
    have evenScale : Even scale := by refine ⟨2 ^ a, ?_⟩; dsimp [scale]; rw [pow_succ]; omega
    apply (Nat.not_even_iff_odd.mpr oddPrime)
    rw [equal]; exact evenScale.mul_right _
  obtain ⟨bounded, quotient, positive, digits⟩ := (sigmaCriterion scale cofactor prime exponent isPrime disjoint exponentPos different).mp (by simpa only [factor, scale] using sumEquation)
  change total / gap = prime at quotient
  change 1 + total % gap * (∑ index ∈ range exponent, prime ^ index) = gap at digits
  by_cases two : half = 1
  · have obstruction := squareCase a cofactor aPos cofactorOdd cofactorSquare cofactorCount
    change cost < total → 0 < total % gap → (total / gap).Prime → scale < total / gap →
      (∀ divisor ∈ cofactor.primeFactors, scale < divisor ∧ divisor < total / gap) →
      1 + total % gap * (total / gap + 1) ≠ gap at obstruction
    rw [quotient] at obstruction
    apply obstruction bounded positive isPrime (primeBounds _ primeMem) between
    have exponentTwo : exponent = 2 := by omega
    simpa [exponentTwo, sum_range_succ, add_comm] using digits
  · have obstruction := higherCase a cofactor aPos cofactorOdd cofactorSquare cofactorCount
    change cost < total → 0 < total % gap → (total / gap).Prime → scale < total / gap →
      (∀ divisor ∈ cofactor.primeFactors, scale < divisor ∧ divisor < total / gap) →
      ∀ length : ℕ, 2 ≤ length → 1 + total % gap * (total / gap + 1) * (∑ index ∈ range length, ((total / gap) ^ 2) ^ index) ≠ gap at obstruction
    rw [quotient] at obstruction
    apply obstruction bounded positive isPrime (primeBounds _ primeMem) between half (by omega)
    rw [twice, pairedUnits, ← mul_assoc] at digits
    exact digits

end OMA.R_OeisA215926_conjecture_1_R1_H2_R1_H2_R1_H2_R1
