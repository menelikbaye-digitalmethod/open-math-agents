import OMAReductions.R_OeisA240088_conjecture_R1

/-! Natural pentagonal indices require a first coordinate equal to `6k-1`, not
merely coprime to six. In addition to sign changes and the binary rotation,
integer instances of two rational isometries of `u²+3v²+24w²` repair this sign. -/

namespace OMA.R_OeisA240088_conjecture_R1_H2_R1

def H1 : Prop := ∀ input : ℕ, ∃ first second third : ℤ,
  first ^ 2 + 3 * second ^ 2 + 24 * third ^ 2 = 24 * (input : ℤ) + 4 ∧
  0 ≤ first ∧ (first % 6 = 1 ∨ first % 6 = 5)

def H2 : Prop := ∀ (input : ℕ) (first second third : ℤ),
  (∃ prime ∈ (8 * input + 1).primeFactors, Odd ((8 * input + 1).factorization prime) ∧
    ¬ ∃ left right : ℕ, prime = left ^ 2 + 2 * right ^ 2) →
  first ^ 2 + 3 * second ^ 2 + 24 * third ^ 2 = 24 * (input : ℤ) + 4 →
  7 ≤ first → first % 6 = 1 → (third.natAbs : ℤ) % 5 ≠ first % 5 →
  (∀ candidate : ℤ, -1 ≤ candidate → candidate % 6 = 5 → ¬ (
    (∃ signed : ℤ, signed ^ 2 = second ^ 2 ∧
      (2 * candidate) ^ 2 = (first + 3 * signed) ^ 2) ∨
    (∃ signed quotient : ℤ, signed ^ 2 = third ^ 2 ∧ signed = first + 5 * quotient ∧
      candidate ^ 2 = (5 * first + 24 * quotient) ^ 2) ∨
    (∃ signed quotient orientation : ℤ, signed ^ 2 = third ^ 2 ∧ second = signed + 3 * quotient ∧
      orientation ^ 2 = (quotient + 3 * signed) ^ 2 ∧
      (2 * candidate) ^ 2 = (first + 3 * orientation) ^ 2))) →
  ∃ candidate other last : ℤ, -1 ≤ candidate ∧ candidate % 6 = 5 ∧
    candidate ^ 2 + 3 * other ^ 2 + 24 * last ^ 2 = 24 * (input : ℤ) + 4

theorem binary_rotation (first signed candidate : ℤ)
    (numerator : (2 * candidate) ^ 2 = (first + 3 * signed) ^ 2) :
    ∃ other : ℤ, candidate ^ 2 + 3 * other ^ 2 = first ^ 2 + 3 * signed ^ 2 := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp numerator with same | opposite
  · refine ⟨candidate - 2 * signed, ?_⟩
    rw [show first = 2 * candidate - 3 * signed by linarith]; ring
  · refine ⟨-candidate - 2 * signed, ?_⟩
    rw [show first = -2 * candidate - 3 * signed by linarith]; ring

theorem rotate_five (first second third signed quotient candidate : ℤ)
    (orientation : signed ^ 2 = third ^ 2) (divisible : signed = first + 5 * quotient)
    (coordinate : candidate ^ 2 = (5 * first + 24 * quotient) ^ 2) :
    candidate ^ 2 + 3 * second ^ 2 + 24 * quotient ^ 2 =
      first ^ 2 + 3 * second ^ 2 + 24 * third ^ 2 := by
  rw [← orientation, divisible, coordinate]; ring

theorem rotate_three_then_two (first second third signed quotient orientation candidate : ℤ)
    (sign : signed ^ 2 = third ^ 2) (divisible : second = signed + 3 * quotient)
    (chosen : orientation ^ 2 = (quotient + 3 * signed) ^ 2)
    (coordinate : (2 * candidate) ^ 2 = (first + 3 * orientation) ^ 2) :
    ∃ other : ℤ, candidate ^ 2 + 3 * other ^ 2 + 24 * quotient ^ 2 =
      first ^ 2 + 3 * second ^ 2 + 24 * third ^ 2 := by
  obtain ⟨other, rotated⟩ := binary_rotation first orientation candidate coordinate
  refine ⟨other, ?_⟩
  rw [rotated, chosen, ← sign, divisible]; ring

theorem pentagonal_identity (index : ℕ) :
    (6 * (index : ℤ) - 1) ^ 2 = 24 * (Nat.polygonalNumber 5 index : ℤ) + 1 := by
  cases index with
  | zero => norm_num
  | succ prior =>
    have parity : 2 ∣ 3 * (prior + 1) * prior := by
      rcases Nat.even_or_odd prior with ⟨half, value⟩ | ⟨half, value⟩
      · exact ⟨3 * (prior + 1) * half, by rw [value]; ring⟩
      · exact ⟨3 * prior * (half + 1), by rw [value]; ring⟩
    have exactHalf : (2 : ℤ) * ((3 * (prior + 1) * prior / 2 : ℕ) : ℤ) =
        3 * ((prior : ℤ) + 1) * prior := by exact_mod_cast Nat.mul_div_cancel' parity
    have value : Nat.polygonalNumber 5 (prior + 1) = 3 * (prior + 1) * prior / 2 + (prior + 1) := by
      simp [Nat.polygonalNumber]
    rw [value]; push_cast at exactHalf ⊢; nlinarith

theorem recover_natural_index (input : ℕ) (first second third : ℤ)
    (lower : -1 ≤ first) (residue : first % 6 = 5)
    (represented : first ^ 2 + 3 * second ^ 2 + 24 * third ^ 2 = 24 * (input : ℤ) + 4) :
    ∃ index : ℕ, index ≤ input + 1 ∧ Nat.polygonalNumber 5 index ≤ input ∧
      ∃ left right : ℕ, 8 * (input - Nat.polygonalNumber 5 index) + 1 = left ^ 2 + 2 * right ^ 2 := by
  let index := ((first + 1) / 6).toNat
  have nonnegative : 0 ≤ (first + 1) / 6 := by omega
  have castIndex : (index : ℤ) = (first + 1) / 6 := Int.toNat_of_nonneg nonnegative
  have identity := pentagonal_identity index
  have firstEq : 6 * (index : ℤ) - 1 = first := by rw [castIndex]; omega
  rw [firstEq] at identity
  have leftSquare : (second.natAbs : ℤ) ^ 2 = second ^ 2 := Int.natAbs_pow_two second
  have thirdSquare : (third.natAbs : ℤ) ^ 2 = third ^ 2 := Int.natAbs_pow_two third
  have positiveBinary : 0 < second ^ 2 + 8 * third ^ 2 := by
    by_contra! nonpos
    have zero : second ^ 2 + 8 * third ^ 2 = 0 := by nlinarith [sq_nonneg second, sq_nonneg third]
    omega
  have boundInt : (Nat.polygonalNumber 5 index : ℤ) ≤ input := by nlinarith
  have bound : Nat.polygonalNumber 5 index ≤ input := by exact_mod_cast boundInt
  have small : index ≤ Nat.polygonalNumber 5 index := by unfold Nat.polygonalNumber; omega
  refine ⟨index, by omega, bound, second.natAbs, 2 * third.natAbs, ?_⟩
  have asInt : 8 * ((input : ℤ) - Nat.polygonalNumber 5 index) + 1 =
      (second.natAbs : ℤ) ^ 2 + 2 * (2 * (third.natAbs : ℤ)) ^ 2 := by
    nlinarith only [identity, represented, leftSquare, thirdSquare]
  rw [← Nat.cast_sub bound] at asInt
  exact_mod_cast asInt

theorem automatic_mod_five (input : ℕ) (first second third : ℤ) (nonnegative : 0 ≤ first)
    (unfavorable : first % 6 = 1) (aligned : (third.natAbs : ℤ) % 5 = first % 5)
    (represented : first ^ 2 + 3 * second ^ 2 + 24 * third ^ 2 = 24 * (input : ℤ) + 4) :
    ∃ index : ℕ, index ≤ input + 1 ∧ Nat.polygonalNumber 5 index ≤ input ∧
      ∃ left right : ℕ, 8 * (input - Nat.polygonalNumber 5 index) + 1 = left ^ 2 + 2 * right ^ 2 := by
  let signed : ℤ := third.natAbs
  let quotient := (signed - first) / 5
  let candidate := 5 * first + 24 * quotient
  have divisible : signed = first + 5 * quotient := by dsimp [quotient, signed]; omega
  have scaled : 5 * candidate = first + 24 * signed := by dsimp [candidate]; omega
  have positive : 0 ≤ signed := Int.natCast_nonneg _
  have residue : candidate % 6 = 5 := by dsimp [candidate]; omega
  have norm := rotate_five first second third signed quotient candidate (Int.natAbs_pow_two third) divisible rfl
  exact recover_natural_index input candidate second quotient (by omega) residue (norm.trans represented)

theorem main : H1 → H2 → OMA.R_OeisA240088_conjecture_R1.H2 := by
  intro seed remaining input obstruction
  obtain ⟨first, second, third, represented, nonnegative, residue⟩ := seed input
  rcases residue with unfavorable | favorable
  · by_cases smallest : first = 1
    · subst first
      exact recover_natural_index input (-1) second third (by decide) (by decide) (by simpa using represented)
    by_cases aligned : (third.natAbs : ℤ) % 5 = first % 5
    · exact automatic_mod_five input first second third nonnegative unfavorable aligned represented
    let attainable := fun candidate : ℤ =>
      (∃ signed : ℤ, signed ^ 2 = second ^ 2 ∧ (2 * candidate) ^ 2 = (first + 3 * signed) ^ 2) ∨
      (∃ signed quotient : ℤ, signed ^ 2 = third ^ 2 ∧ signed = first + 5 * quotient ∧
        candidate ^ 2 = (5 * first + 24 * quotient) ^ 2) ∨
      (∃ signed quotient orientation : ℤ, signed ^ 2 = third ^ 2 ∧ second = signed + 3 * quotient ∧
        orientation ^ 2 = (quotient + 3 * signed) ^ 2 ∧ (2 * candidate) ^ 2 = (first + 3 * orientation) ^ 2)
    by_cases possible : ∃ candidate : ℤ, -1 ≤ candidate ∧ candidate % 6 = 5 ∧ attainable candidate
    · obtain ⟨candidate, lower, congruence, rotation⟩ := possible
      rcases rotation with ⟨signed, sign, coordinate⟩ |
        ⟨signed, quotient, sign, divisible, coordinate⟩ | ⟨signed, quotient, direction, sign, divisible, chosen, coordinate⟩
      · obtain ⟨other, norm⟩ := binary_rotation first signed candidate coordinate
        apply recover_natural_index input candidate other third lower congruence
        rw [norm, sign, represented]
      · apply recover_natural_index input candidate second quotient lower congruence
        exact (rotate_five first second third signed quotient candidate sign divisible coordinate).trans represented
      · obtain ⟨other, norm⟩ := rotate_three_then_two first second third signed quotient direction candidate
          sign divisible chosen coordinate
        exact recover_natural_index input candidate other quotient lower congruence (norm.trans represented)
    · obtain ⟨candidate, other, last, lower, congruence, norm⟩ := remaining input first second third
        obstruction represented (by omega) unfavorable aligned (fun cand low good hit => possible ⟨cand, low, good, hit⟩)
      exact recover_natural_index input candidate other last lower congruence norm
  · exact recover_natural_index input first second third (by omega) favorable represented

end OMA.R_OeisA240088_conjecture_R1_H2_R1
