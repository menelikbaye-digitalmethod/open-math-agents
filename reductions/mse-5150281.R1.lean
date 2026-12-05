import OMAStatements.S_mse_5150281
import Mathlib

namespace OMA.R_mse_5150281_R1

open Finset OMA.S_mse_5150281

def H1 : Prop := ∀ prime : ℕ, prime.Prime → Odd prime → 7 < prime →
  (2 * prime + 1).Prime → ∃ support : Finset ℤ,
    Odd support.card ∧ support.card ≤ prime ∧ (∀ value ∈ support, 1 < |value|) ∧
    (∑ value ∈ support, (value ^ prime - jacobiSym value (2 * prime + 1)) /
      ((2 * prime + 1 : ℕ) : ℤ)) = 0 ∧ |∑ value ∈ support, jacobiSym value (2 * prime + 1)| ≤ 1

def H2 : Prop := ∀ prime : ℕ, prime.Prime → Odd prime → 7 < prime →
  ¬ (2 * prime + 1).Prime → ∃ support : Finset ℤ, 0 ∉ support ∧
    (∑ value ∈ support, value ^ prime) = 0 ∧
    ((Odd support.card ∧ support.card ≤ prime) ∨
     (Even support.card ∧ support.card ≤ prime + 1 ∧ 1 ∈ support ∧ -1 ∉ support))

theorem extend_pairs (prime : ℕ) (parity : Odd prime) (support : Finset ℤ)
    (valid : ∀ value ∈ support, 1 < |value|) (pairs : ℕ) :
    ∃ extended : Finset ℤ, extended.card = support.card + 2 * pairs ∧
      (∀ value ∈ extended, 1 < |value|) ∧
      ∑ value ∈ extended, value ^ prime = ∑ value ∈ support, value ^ prime := by
  induction pairs with
  | zero => exact ⟨support, by simp, valid, rfl⟩
  | succ pairs ih =>
    obtain ⟨previous, size, magnitudes, total⟩ := ih
    let fresh := (∑ value ∈ previous, |value|) + 2
    have positive : 1 < fresh := by
      have nonnegative := sum_nonneg (s := previous) (fun value _ => abs_nonneg value)
      dsimp [fresh]; omega
    have below {value : ℤ} (member : value ∈ previous) : |value| < fresh := by
      have bound := single_le_sum (fun entry (_ : entry ∈ previous) => abs_nonneg entry) member
      dsimp [fresh]; omega
    have outside : fresh ∉ previous := by
      intro member
      have bound := below member
      rw [abs_of_pos (by omega : 0 < fresh)] at bound
      omega
    have negOutside : -fresh ∉ previous := by
      intro member
      have bound := below member
      rw [abs_neg, abs_of_pos (by omega : 0 < fresh)] at bound
      omega
    have newOutside : -fresh ∉ insert fresh previous := by simp [negOutside, show -fresh ≠ fresh by omega]
    refine ⟨insert (-fresh) (insert fresh previous), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem newOutside, card_insert_of_notMem outside, size]; omega
    · intro value member
      rcases mem_insert.mp member with rfl | member
      · simpa [abs_of_pos (by omega : 0 < fresh)] using positive
      rcases mem_insert.mp member with rfl | member
      · simpa [abs_of_pos (by omega : 0 < fresh)] using positive
      exact magnitudes value member
    · rw [sum_insert newOutside, sum_insert outside, parity.neg_pow, total]; ring

theorem realize_core {prime : ℕ} (parity : Odd prime) (support : Finset ℤ)
    (oddSize : Odd support.card) (short : support.card ≤ prime)
    (valid : ∀ value ∈ support, 1 < |value|) :
    ∃ entries : Fin prime → ℤ, Solves prime (∑ value ∈ support, value ^ prime) entries := by
  classical
  obtain ⟨extended, size, magnitudes, total⟩ := extend_pairs prime parity support valid
    ((prime - support.card) / 2)
  have length : extended.card = prime := by
    obtain ⟨halfPrime, primeEq⟩ := parity
    obtain ⟨halfSize, sizeEq⟩ := oddSize
    omega
  let enumeration := (extended.equivFinOfCardEq length).symm
  refine ⟨fun index => (enumeration index : ℤ), Subtype.val_injective.comp enumeration.injective,
    fun index => magnitudes _ (enumeration index).property, ?_⟩
  exact (enumeration.sum_comp (fun value : extended => (value : ℤ) ^ prime)).trans
    ((sum_coe_sort extended (fun value : ℤ => value ^ prime)).trans total)

private theorem carry_identity (prime : ℕ) (safe : (2 * prime + 1).Prime) (support : Finset ℤ) :
    ∑ value ∈ support, value ^ prime = ((2 * prime + 1 : ℕ) : ℤ) *
      (∑ value ∈ support, (value ^ prime - jacobiSym value (2 * prime + 1)) /
        ((2 * prime + 1 : ℕ) : ℤ)) + ∑ value ∈ support, jacobiSym value (2 * prime + 1) := by
  let modulus := 2 * prime + 1
  let : Fact modulus.Prime := ⟨safe⟩
  have half : modulus / 2 = prime := by dsimp [modulus]; omega
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro value _
  have castEq : (jacobiSym value modulus : ZMod modulus) = ((value ^ prime : ℤ) : ZMod modulus) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, half, Int.cast_pow]
  have divides := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ modulus).mp castEq
  change value ^ prime = (modulus : ℤ) * ((value ^ prime - jacobiSym value modulus) / modulus) + _
  rw [Int.mul_ediv_cancel' divides]; ring

theorem carry_test (prime : ℕ) (positive : 0 < prime) (safe : (2 * prime + 1).Prime)
    (support : Finset ℤ) (short : support.card ≤ prime) :
    |∑ value ∈ support, value ^ prime| ≤ 1 ↔
    (∑ value ∈ support, (value ^ prime - jacobiSym value (2 * prime + 1)) /
      ((2 * prime + 1 : ℕ) : ℤ)) = 0 ∧ |∑ value ∈ support, jacobiSym value (2 * prime + 1)| ≤ 1 := by
  let modulus := 2 * prime + 1
  let : Fact modulus.Prime := ⟨safe⟩
  let signs := ∑ value ∈ support, jacobiSym value modulus
  let carries := ∑ value ∈ support, (value ^ prime - jacobiSym value modulus) / (modulus : ℤ)
  have identity : ∑ value ∈ support, value ^ prime = (modulus : ℤ) * carries + signs :=
    carry_identity prime safe support
  have bound : |signs| ≤ (prime : ℤ) := calc
    |signs| ≤ ∑ value ∈ support, |jacobiSym value modulus| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _value ∈ support, (1 : ℤ) := by
      apply sum_le_sum
      intro value _
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      by_cases zero : (value : ZMod modulus) = 0
      · rw [(legendreSym.eq_zero_iff modulus value).mpr zero]; norm_num
      · rcases legendreSym.eq_one_or_neg_one modulus zero with eq | eq <;> rw [eq] <;> norm_num
    _ = (support.card : ℤ) := by simp
    _ ≤ prime := by exact_mod_cast short
  change |∑ value ∈ support, value ^ prime| ≤ 1 ↔ carries = 0 ∧ |signs| ≤ 1
  rw [identity]
  constructor
  · intro small
    have limits := abs_le.mp small
    have signLimits := abs_le.mp bound
    have size : (modulus : ℤ) = 2 * (prime : ℤ) + 1 := by dsimp [modulus]
    have nonnegative : 0 ≤ (modulus : ℤ) := by positivity
    have primePos : 0 < (prime : ℤ) := by exact_mod_cast positive
    have zero : carries = 0 := by
      rcases lt_trichotomy carries 0 with less | equal | greater
      · have below := mul_le_mul_of_nonneg_left (show carries ≤ -1 by omega) nonnegative
        rw [mul_neg_one] at below
        omega
      · exact equal
      · have above := mul_le_mul_of_nonneg_left (show 1 ≤ carries by omega) nonnegative
        rw [mul_one] at above
        omega
    exact ⟨zero, by simpa [zero] using small⟩
  · rintro ⟨zero, small⟩; simpa [zero] using small

theorem zero_requires_multiple (prime : ℕ) (positive : 0 < prime) (safe : (2 * prime + 1).Prime)
    (support : Finset ℤ) (short : support.card ≤ prime) (oddSize : Odd support.card)
    (zero : ∑ value ∈ support, value ^ prime = 0) :
    ∃ value ∈ support, ((2 * prime + 1 : ℕ) : ℤ) ∣ value := by
  let modulus := 2 * prime + 1
  let : Fact modulus.Prime := ⟨safe⟩
  have carry := ((carry_test prime positive safe support short).mp (by rw [zero]; norm_num)).1
  have identity := carry_identity prime safe support
  rw [zero, carry, mul_zero, zero_add] at identity
  by_contra! none
  have unit {value : ℤ} (member : value ∈ support) : (jacobiSym value modulus : ZMod 2) = 1 := by
    have notZero : (value : ZMod modulus) ≠ 0 := fun eq =>
      none value member ((ZMod.intCast_zmod_eq_zero_iff_dvd value modulus).mp eq)
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    rcases legendreSym.eq_one_or_neg_one modulus notZero with eq | eq <;> rw [eq] <;> decide
  have even : (support.card : ZMod 2) = 0 := calc
    _ = ∑ _value ∈ support, (1 : ZMod 2) := by simp
    _ = ∑ value ∈ support, (jacobiSym value modulus : ZMod 2) := sum_congr rfl (fun _ member => (unit member).symm)
    _ = ((∑ value ∈ support, jacobiSym value modulus : ℤ) : ZMod 2) := by push_cast; rfl
    _ = 0 := by rw [← identity]; simp
  have divides := (ZMod.natCast_eq_zero_iff support.card 2).mp even
  obtain ⟨half, size⟩ := oddSize
  omega

private theorem small_member {value : ℤ} (small : |value| ≤ 1) : value ∈ ({-1, 0, 1} : Set ℤ) := by
  have limits := abs_le.mp small
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_5150281.main := by
  intro modular homogeneous prime primality parity
  by_cases larger : 7 < prime
  · by_cases safe : (2 * prime + 1).Prime
    · obtain ⟨support, oddSize, short, valid, carry, imbalance⟩ := modular prime primality parity larger safe
      have small := (carry_test prime primality.pos safe support short).mpr ⟨carry, imbalance⟩
      exact ⟨_, small_member small, realize_core parity support oddSize short valid⟩
    · obtain ⟨support, nonzero, total, cases⟩ := homogeneous prime primality parity larger safe
      rcases cases with ⟨oddSize, short⟩ | ⟨evenSize, short, unit, noNegativeUnit⟩
      · let scaled := support.image (fun value => 2 * value)
        have injection : Function.Injective (fun value : ℤ => 2 * value) := by
          intro left right eq
          change 2 * left = 2 * right at eq
          omega
        have size : scaled.card = support.card := card_image_of_injective _ injection
        have valid : ∀ value ∈ scaled, 1 < |value| := by
          intro value member
          obtain ⟨old, present, rfl⟩ := mem_image.mp member
          have nz : old ≠ 0 := fun eq => nonzero (eq ▸ present)
          rcases lt_or_gt_of_ne nz with neg | pos
          · rw [abs_of_neg (by omega : 2 * old < 0)]; omega
          · rw [abs_of_pos (by omega : 0 < 2 * old)]; omega
        have scaledTotal : ∑ value ∈ scaled, value ^ prime = 0 := by
          dsimp only [scaled]
          rw [sum_image (fun _ _ _ _ eq => injection eq)]
          simp only [mul_pow, ← mul_sum, total, mul_zero]
        exact ⟨0, by simp, scaledTotal ▸ realize_core parity scaled (size ▸ oddSize) (size ▸ short) valid⟩
      · let rest := support.erase 1
        have size : rest.card + 1 = support.card := card_erase_add_one unit
        have oddSize : Odd rest.card := by
          obtain ⟨half, eq⟩ := evenSize
          exact ⟨half - 1, by omega⟩
        have valid : ∀ value ∈ rest, 1 < |value| := by
          intro value member
          obtain ⟨notOne, present⟩ := mem_erase.mp member
          have nz : value ≠ 0 := fun eq => nonzero (eq ▸ present)
          have notNegOne : value ≠ -1 := fun eq => noNegativeUnit (eq ▸ present)
          by_cases sign : 0 ≤ value
          · rw [abs_of_nonneg sign]; omega
          · rw [abs_of_neg (by omega)]; omega
        have stripped : ∑ value ∈ rest, value ^ prime = -1 := by
          have eq := sum_erase_add support (fun value : ℤ => value ^ prime) unit
          rw [total, one_pow] at eq
          dsimp only [rest]; omega
        exact ⟨-1, by simp, stripped ▸ realize_core parity rest oddSize (by omega) valid⟩
  · have cases : prime = 3 ∨ prime = 5 ∨ prime = 7 := by
      have lower := primality.two_le
      obtain ⟨half, eq⟩ := parity
      omega
    rcases cases with rfl | rfl | rfl
    · refine ⟨1, by simp, ![-12, 9, 10], ?_, ?_, ?_⟩ <;> decide
    · refine ⟨0, by simp, ![27, 84, 110, 133, -144], ?_, ?_, ?_⟩ <;> decide
    · refine ⟨-1, by simp, ![2816, 1348, 1146, -2787, -1951, -1031, -130], ?_, ?_, ?_⟩ <;> decide

end OMA.R_mse_5150281_R1
