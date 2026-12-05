import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2

/-!
# Primitive cofactors on the valuation-two branch of Erdős 936

Every powerful value on this branch forces the exponent to contain 964754081. For
its largest prime factor `P`, the cofactor `(16^P+1)/17` must itself be powerful.
All its prime factors are 1 modulo 16, but the cofactor is 17 modulo 32. This
forces a prime `q` congruent to 17 modulo 32 whose cube divides both `16^P+1`
and `2^(q-1)-1`. The remaining tasks separate large exceptional prime indices
from exponents with all their prime factors in a fixed finite range.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1

open Nat Filter

theorem prime_shape {index factor : ℕ} (primeIndex : index.Prime) (large : 17 < index)
    (primeFactor : factor.Prime) (divides : factor ∣ 16 ^ index + 1) (notSeventeen : factor ≠ 17) :
    index ∣ factor - 1 ∧ factor % 16 = 1 := by
  let _ : Fact factor.Prime := ⟨primeFactor⟩
  have oddIndex := primeIndex.odd_of_ne_two (by omega)
  have notTwo : factor ≠ 2 := by
    rintro rfl
    obtain ⟨rest, shape⟩ := Nat.exists_eq_succ_of_ne_zero primeIndex.ne_zero
    rw [shape, pow_succ] at divides
    omega
  have twoNe : (2 : ZMod factor) ≠ 0 := by
    intro zero
    have divTwo : factor ∣ 2 := (ZMod.natCast_eq_zero_iff 2 factor).mp (by simpa using zero)
    have := Nat.le_of_dvd (by decide : 0 < 2) divTwo
    have := primeFactor.two_le
    omega
  have negNe : (-1 : ZMod factor) ≠ 1 := fun equal ↦ twoNe (by linear_combination -equal)
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr divides
  push_cast at zero
  have negative : (16 : ZMod factor) ^ index = -1 := by linear_combination zero
  have sixteen : (2 : ZMod factor) ^ 4 = 16 := by norm_num
  have nonzero : (16 : ZMod factor) ≠ 0 := sixteen ▸ pow_ne_zero 4 twoNe
  constructor
  · have squared : ((16 : ZMod factor) ^ 2) ^ index = 1 := by rw [pow_right_comm, negative]; ring
    rcases (Nat.dvd_prime primeIndex).mp (orderOf_dvd_of_pow_eq_one squared) with small | full
    · have fixed := orderOf_eq_one_iff.mp small
      obtain ⟨rest, shape⟩ := oddIndex
      have collapse : (16 : ZMod factor) ^ index = 16 := by
        rw [shape, pow_succ, pow_mul, fixed, one_pow, one_mul]
      have div17 : factor ∣ 17 := (ZMod.natCast_eq_zero_iff 17 factor).mp (by
        have equal := collapse.symm.trans negative
        push_cast
        linear_combination equal)
      exact (notSeventeen ((Nat.dvd_prime_two_le (by decide : Nat.Prime 17) primeFactor.two_le).mp div17)).elim
    · rw [← full]
      exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero 2 nonzero)
  · let value : ZMod factor := 2 ^ index
    have fourth : value ^ 4 = -1 := by
      dsimp [value]
      rw [pow_right_comm, sixteen, negative]
    have eighth : value ^ 8 = 1 := by
      rw [show 8 = 4 * 2 by decide, pow_mul, fourth]; ring
    have dividesEight := orderOf_dvd_of_pow_eq_one eighth
    have notFour : ¬ orderOf value ∣ 4 :=
      fun dividesFour ↦ negNe (fourth.symm.trans (orderOf_dvd_iff_pow_eq_one.mp dividesFour))
    have bound := Nat.le_of_dvd (by decide : 0 < 8) dividesEight
    have check : ∀ divisor : Fin 9, divisor.val ∣ 8 → ¬ divisor.val ∣ 4 → divisor.val = 8 := by decide
    have exactOrder : orderOf value = 8 := check ⟨orderOf value, by omega⟩ dividesEight notFour
    have dividesField := ZMod.orderOf_dvd_card_sub_one (pow_ne_zero index twoNe)
    change orderOf value ∣ factor - 1 at dividesField
    rw [exactOrder] at dividesField
    have atLeast := primeFactor.two_le
    have modEight : factor % 8 = 1 := by omega
    obtain ⟨root, square⟩ := (ZMod.exists_sq_eq_two_iff notTwo).mpr (Or.inl modEight)
    have rootNe : root ≠ 0 := fun zeroRoot ↦ twoNe (by simpa only [zeroRoot, zero_mul] using square)
    have same : value = (root ^ index) ^ 2 := by
      dsimp [value]; rw [square, ← pow_two, pow_right_comm]
    have half : value ^ ((factor - 1) / 2) = 1 := by
      rw [same, ← pow_mul, show 2 * ((factor - 1) / 2) = factor - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one (pow_ne_zero index rootNe)
    have doubleDiv := orderOf_dvd_of_pow_eq_one half
    rw [exactOrder] at doubleDiv
    omega

theorem odd_lift {factor base scale : ℕ} (primeFactor : factor.Prime) (oddFactor : Odd factor)
    (divides : factor ∣ base + 1) (oddScale : Odd scale) (absent : ¬ factor ∣ scale) (degree : ℕ) :
    factor ^ degree ∣ base ^ scale + 1 ↔ factor ^ degree ∣ base + 1 := by
  let _ : Fact factor.Prime := ⟨primeFactor⟩
  have notBase : ¬ factor ∣ base := fun shared ↦
    primeFactor.not_dvd_one (by simpa using Nat.dvd_sub divides shared)
  have same : padicValNat factor (base ^ scale + 1) = padicValNat factor (base + 1) := by
    simpa [padicValNat.eq_zero_of_not_dvd absent] using
      padicValNat.pow_add_pow (p := factor) (x := base) (y := 1) oddFactor divides notBase oddScale
  rw [Nat.pow_dvd_iff_le_padicValNat primeFactor.ne_one (Nat.succ_ne_zero _),
    Nat.pow_dvd_iff_le_padicValNat primeFactor.ne_one (Nat.succ_ne_zero _), same]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem seed_index_prime : Nat.Prime 354689 := by norm_num

theorem seed_value : (16 : ℕ) ^ 354689 = (((16 ^ 128) ^ 17) ^ 163) * 16 := by
  rw [← pow_mul, ← pow_mul, ← pow_succ]

theorem seed_divides : 964754081 ∣ (16 ^ 354689 + 1 : ℕ) := by rw [seed_value]; decide

theorem seed_simple : ¬ 964754081 ^ 2 ∣ (16 ^ 354689 + 1 : ℕ) := by rw [seed_value]; decide

theorem seed_prime : Nat.Prime 964754081 := by
  let factor := Nat.minFac 964754081
  have primeFactor : factor.Prime := Nat.minFac_prime (by decide)
  have divides : factor ∣ 964754081 := Nat.minFac_dvd _
  have different : factor ≠ 17 := fun equal ↦ (by decide : ¬ 17 ∣ 964754081) (equal ▸ divides)
  have result := (prime_shape seed_index_prime (by decide) primeFactor (dvd_trans divides seed_divides) different).1
  have atLeast := primeFactor.two_le
  have large := Nat.le_of_dvd (by omega : 0 < factor - 1) result
  by_contra composite
  have square := Nat.minFac_sq_le_self (by decide : 0 < 964754081) composite
  change factor ^ 2 ≤ 964754081 at square
  have lower := Nat.pow_le_pow_left (show 354689 ≤ factor by omega) 2
  have beyond : 964754081 < (354689 : ℕ) ^ 2 := by decide
  omega

theorem cube_from_residue {value : ℕ} (positive : 0 < value) (residue : value % 32 = 17)
    (allOne : ∀ factor ∈ value.primeFactors, factor % 16 = 1) (powerful : value.Powerful) :
    ∃ factor ∈ value.primeFactors, factor % 32 = 17 ∧ factor ^ 3 ∣ value := by
  by_contra! none
  have each (factor : ℕ) (member : factor ∈ value.primeFactors) :
      factor ^ value.factorization factor ≡ 1 [MOD 32] := by
    have one := allOne factor member
    have choices : factor % 32 = 1 ∨ factor % 32 = 17 := by omega
    rcases choices with first | second
    · have congruent : factor ≡ 1 [MOD 32] := first
      simpa using congruent.pow (value.factorization factor)
    · have primeFactor := Nat.prime_of_mem_primeFactors member
      have two := (primeFactor.pow_dvd_iff_le_factorization positive.ne').mp (powerful factor member)
      have notThree := none factor member second
      rw [primeFactor.pow_dvd_iff_le_factorization positive.ne'] at notThree
      have degree : value.factorization factor = 2 := by omega
      have congruent : factor ≡ 17 [MOD 32] := second
      rw [degree]
      exact (congruent.pow 2).trans (by decide)
  have whole : value ≡ 1 [MOD 32] := by
    rw [Nat.prod_primeFactors_pow_factorization positive.ne']
    exact Finset.prod_induction _ (fun total : ℕ ↦ total ≡ 1 [MOD 32])
      (fun _ _ left right ↦ by simpa using left.mul right) (by rfl) each
  change value % 32 = 1 % 32 at whole
  omega

theorem cube_fermat {index factor : ℕ} (oddIndex : Odd index) (residue : factor % 32 = 17)
    (indexDiv : index ∣ factor - 1) (cube : factor ^ 3 ∣ 16 ^ index + 1) :
    factor ^ 3 ∣ (2 ^ (factor - 1) - 1 : ℕ) := by
  have coprime : Nat.Coprime 8 index := (Nat.coprime_two_left.mpr oddIndex).pow_left 3
  have eight : 8 ∣ factor - 1 := by omega
  obtain ⟨scale, equation⟩ := coprime.mul_dvd_of_dvd_of_dvd eight indexDiv
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr cube
  push_cast at zero
  have negative : (16 : ZMod (factor ^ 3)) ^ index = -1 := by linear_combination zero
  have seed : (2 : ZMod (factor ^ 3)) ^ (8 * index) = 1 := by
    rw [show 8 * index = (4 * index) * 2 by ring, pow_mul, pow_mul,
      show (2 : ZMod (factor ^ 3)) ^ 4 = 16 by norm_num, negative]; ring
  have fermat : (2 : ZMod (factor ^ 3)) ^ (factor - 1) = 1 := by rw [equation, pow_mul, seed, one_pow]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have pos : 0 < (2 : ℕ) ^ (factor - 1) := pow_pos (by decide) _
  rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ) ^ (factor - 1))]
  push_cast
  exact sub_eq_zero.mpr fermat

theorem primitive_cube {index scale : ℕ} (primeIndex : index.Prime) (large : 17 < index)
    (oddScale : Odd scale) (maximal : ∀ factor : ℕ, factor.Prime → index < factor → ¬ factor ∣ scale)
    (powerful : ((16 ^ index) ^ scale + 1 : ℕ).Powerful) :
    ((16 ^ index + 1) / 17 : ℕ).Powerful ∧ ∃ factor : ℕ, factor.Prime ∧ factor % 32 = 17 ∧
      index ∣ factor - 1 ∧ factor ^ 3 ∣ 16 ^ index + 1 ∧ factor ^ 3 ∣ 2 ^ (factor - 1) - 1 := by
  have oddIndex := primeIndex.odd_of_ne_two (by omega)
  have div17 : 17 ∣ 16 ^ index + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow 16 1 oddIndex
  let cofactor := (16 ^ index + 1) / 17
  have split : 16 ^ index + 1 = 17 * cofactor := (Nat.mul_div_cancel' div17).symm
  have positive : 0 < cofactor := Nat.pos_of_ne_zero (fun empty ↦
    Nat.succ_ne_zero _ (by simpa only [empty, Nat.mul_zero] using split))
  have notIndex : ¬ 17 ∣ index := by
    intro divides
    have equal := (Nat.dvd_prime_two_le primeIndex (by decide : 2 ≤ 17)).mp divides
    omega
  have notCofactor : ¬ 17 ∣ cofactor := by
    rintro ⟨extra, multiple⟩
    have squared : 17 ^ 2 ∣ 16 ^ index + 1 := ⟨extra, by rw [split, multiple]; ring⟩
    have small := (odd_lift (by decide : Nat.Prime 17) (by decide) (by decide : 17 ∣ 16 + 1)
      oddIndex notIndex 2).mp squared
    exact (by decide : ¬ 17 ^ 2 ∣ 16 + 1) small
  have shape (factor : ℕ) (member : factor ∈ cofactor.primeFactors) :
      index ∣ factor - 1 ∧ factor % 16 = 1 := by
    have divides := Nat.dvd_of_mem_primeFactors member
    exact prime_shape primeIndex large (Nat.prime_of_mem_primeFactors member)
      (split ▸ dvd_mul_of_dvd_right divides 17) (fun equal ↦ notCofactor (equal ▸ divides))
  have full : cofactor.Powerful := by
    intro factor member
    have primeFactor := Nat.prime_of_mem_primeFactors member
    have aboveTwo := primeFactor.two_le
    obtain ⟨indexDiv, residue⟩ := shape factor member
    have lower := Nat.le_of_dvd (by omega : 0 < factor - 1) indexDiv
    have above : index < factor := by omega
    have oddFactor := primeFactor.odd_of_ne_two (by omega)
    have inSeed : factor ∣ 16 ^ index + 1 := split ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors member) 17
    have lift := odd_lift primeFactor oddFactor inSeed oddScale (maximal factor primeFactor above)
    have inPower : factor ∣ (16 ^ index) ^ scale + 1 := by simpa using (lift 1).mpr (by simpa using inSeed)
    have inSquare := (lift 2).mp (powerful factor (primeFactor.mem_primeFactors inPower (Nat.succ_ne_zero _)))
    have notSmall : ¬ factor ∣ 17 := fun divides ↦ (by omega : ¬ factor ≤ 17) (Nat.le_of_dvd (by decide) divides)
    have cop := (primeFactor.coprime_iff_not_dvd.mpr notSmall).pow_left 2
    exact cop.dvd_of_dvd_mul_left (split ▸ inSquare)
  have thirtyTwo : 32 ∣ 16 ^ index := dvd_trans (by decide : 32 ∣ 16 ^ 2) (pow_dvd_pow 16 (by omega : 2 ≤ index))
  have residue : cofactor % 32 = 17 := by omega
  obtain ⟨factor, member, congruent, cube⟩ := cube_from_residue positive residue (fun factor member ↦ (shape factor member).2) full
  have seedCube : factor ^ 3 ∣ 16 ^ index + 1 := split ▸ dvd_mul_of_dvd_right cube 17
  exact ⟨full, factor, Nat.prime_of_mem_primeFactors member, congruent, (shape factor member).1,
    seedCube, cube_fermat oddIndex congruent (shape factor member).1 seedCube⟩

theorem odd_scale {exponent index : ℕ} (residue : exponent % 8 = 4) (oddIndex : Odd index)
    (divides : index ∣ exponent) : ∃ scale : ℕ, exponent = (4 * index) * scale ∧ Odd scale := by
  have four : 4 ∣ exponent := by omega
  have cop : Nat.Coprime 4 index := (Nat.coprime_two_left.mpr oddIndex).pow_left 2
  obtain ⟨scale, equation⟩ := cop.mul_dvd_of_dvd_of_dvd four divides
  refine ⟨scale, equation, Nat.odd_iff.mpr ?_⟩
  by_cases evenScale : 2 ∣ scale
  · obtain ⟨extra, multiple⟩ := evenScale
    have eight : 8 ∣ exponent := ⟨index * extra, by rw [equation, multiple]; ring⟩
    omega
  · omega

theorem four_power (index scale : ℕ) : (2 : ℕ) ^ ((4 * index) * scale) = (16 ^ index) ^ scale := by
  rw [pow_mul, pow_mul, show (2 : ℕ) ^ 4 = 16 by decide]

theorem force_seed {exponent : ℕ} (residue : exponent % 8 = 4) (divides : 354689 ∣ exponent)
    (powerful : (2 ^ exponent + 1 : ℕ).Powerful) : 964754081 ∣ exponent := by
  obtain ⟨scale, equation, oddScale⟩ := odd_scale residue (by decide : Odd 354689) divides
  by_contra absent
  have notScale : ¬ 964754081 ∣ scale := fun shared ↦ absent (equation ▸ dvd_mul_of_dvd_right shared _)
  have lifts := odd_lift seed_prime (by decide : Odd 964754081) seed_divides oddScale notScale
  have baseEq : (2 : ℕ) ^ exponent = (16 ^ 354689) ^ scale := equation ▸ four_power _ _
  have member : 964754081 ∈ (2 ^ exponent + 1).primeFactors := by
    apply seed_prime.mem_primeFactors _ (Nat.succ_ne_zero _)
    rw [baseEq]
    simpa only [pow_one] using (lifts 1).mpr (by simpa only [pow_one] using seed_divides)
  have sq := powerful _ member
  rw [baseEq] at sq
  exact seed_simple ((lifts 2).mp sq)

theorem maximal_obstruction {exponent : ℕ} (residue : exponent % 8 = 4) (divides : 354689 ∣ exponent)
    (powerful : (2 ^ exponent + 1 : ℕ).Powerful) :
    964754081 ∣ exponent ∧ ∃ index : ℕ, index.Prime ∧ 964754081 ≤ index ∧
      (∀ factor ∈ exponent.primeFactors, factor ≤ index) ∧
      ((16 ^ index + 1) / 17 : ℕ).Powerful ∧ ∃ factor : ℕ, factor.Prime ∧ factor % 32 = 17 ∧
        index ∣ factor - 1 ∧ factor ^ 3 ∣ 16 ^ index + 1 ∧ factor ^ 3 ∣ 2 ^ (factor - 1) - 1 := by
  have seed := force_seed residue divides powerful
  have nonzero : exponent ≠ 0 := by omega
  have member := seed_prime.mem_primeFactors seed nonzero
  let index := exponent.primeFactors.max' ⟨964754081, member⟩
  have largest (factor : ℕ) (inside : factor ∈ exponent.primeFactors) : factor ≤ index :=
    Finset.le_max' _ _ inside
  have maximalMember : index ∈ exponent.primeFactors := Finset.max'_mem _ _
  have primeIndex := Nat.prime_of_mem_primeFactors maximalMember
  have lower := largest 964754081 member
  have large : 17 < index := by omega
  obtain ⟨scale, equation, oddScale⟩ := odd_scale residue (primeIndex.odd_of_ne_two (by omega))
    (Nat.dvd_of_mem_primeFactors maximalMember)
  have bound (factor : ℕ) (primeFactor : factor.Prime) (greater : index < factor) (inScale : factor ∣ scale) : False :=
    (Nat.not_le_of_lt greater) (largest factor (primeFactor.mem_primeFactors (equation ▸ dvd_mul_of_dvd_right inScale _) nonzero))
  have baseEq : (2 : ℕ) ^ exponent = (16 ^ index) ^ scale := equation ▸ four_power _ _
  exact ⟨seed, index, primeIndex, lower, largest, primitive_cube primeIndex large oddScale bound (baseEq ▸ powerful)⟩

def H1 : Prop :=
  ∀ᶠ index : ℕ in atTop, index.Prime → 964754081 ≤ index →
    (∃ factor : ℕ, factor.Prime ∧ factor % 32 = 17 ∧ index ∣ factor - 1 ∧
      factor ^ 3 ∣ 16 ^ index + 1 ∧ factor ^ 3 ∣ 2 ^ (factor - 1) - 1) →
    ¬ ((16 ^ index + 1) / 17 : ℕ).Powerful

def H2 : Prop :=
  ∀ bound : ℕ, ∀ᶠ exponent : ℕ in atTop, exponent % 8 = 4 → 17 ∣ exponent →
    354689 ∣ exponent → 964754081 ∣ exponent →
    (∀ factor ∈ exponent.primeFactors, factor ≤ bound) →
    ∃ witness : ℕ, witness.Prime ∧ witness ∣ 2 ^ exponent + 1 ∧ ¬ witness ^ 2 ∣ 2 ^ exponent + 1

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2.H3 := by
  intro largeIndices boundedExponents
  obtain ⟨bound, large⟩ := Filter.eventually_atTop.mp largeIndices
  filter_upwards [boundedExponents bound] with exponent small
  intro residue divisors powerful
  obtain ⟨seed, index, primeIndex, lower, maximal, cofactor, exceptional⟩ :=
    maximal_obstruction residue divisors.2 powerful
  by_cases high : bound ≤ index
  · exact large index high primeIndex lower exceptional cofactor
  · have bounded (factor : ℕ) (member : factor ∈ exponent.primeFactors) : factor ≤ bound :=
      (maximal factor member).trans (Nat.le_of_lt (Nat.lt_of_not_ge high))
    obtain ⟨witness, primeWitness, divides, simple⟩ := small residue divisors.1 divisors.2 seed bounded
    exact simple (powerful witness (primeWitness.mem_primeFactors divides (Nat.succ_ne_zero _)))

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1
