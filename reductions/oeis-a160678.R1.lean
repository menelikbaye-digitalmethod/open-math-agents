import OMAStatements.S_oeis_a160678

namespace OMA.R_oeis_a160678_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∃ bound : ℕ, ∀ cofactor : ℕ, 0 < cofactor → ¬ 13 ∣ cofactor →
    σ 1 (13 * cofactor) = 7 * (13 * cofactor) →
    ∀ prime ∈ cofactor.primeFactors, prime ≤ bound

def H2 : Prop := ∃ bound : ℕ, ∀ exponent cofactor excess : ℕ,
    0 < exponent → 0 < cofactor → ¬ 13 ∣ cofactor → 0 < excess →
    σ 1 cofactor = 6 * cofactor + excess →
    (13 ^ (exponent + 1) - 1) * excess = 6 * cofactor →
    ∀ prime ∈ cofactor.primeFactors, prime ≤ bound

theorem abundancy_strict {smaller larger : ℕ} (smallPos : 0 < smaller) (largePos : 0 < larger)
    (divides : smaller ∣ larger) (different : smaller ≠ larger) :
    (σ 1 smaller : ℚ) / smaller < (σ 1 larger : ℚ) / larger := by
  classical
  obtain ⟨multiplier, rfl⟩ := divides
  have factorPos : 0 < multiplier := Nat.pos_of_ne_zero (right_ne_zero_of_mul largePos.ne')
  have factorLarge : 1 < multiplier := by
    by_contra! low
    have unit : multiplier = 1 := by omega
    exact different (by simp [unit])
  let scaled := smaller.divisors.image fun divisor => divisor * multiplier
  have included : scaled ⊆ (smaller * multiplier).divisors := by
    intro value member
    obtain ⟨divisor, factor, rfl⟩ := Finset.mem_image.mp member
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp factor).1 (dvd_refl multiplier), largePos.ne'⟩
  have missing : 1 ∉ scaled := by
    intro found
    obtain ⟨divisor, _, unit⟩ := Finset.mem_image.mp found
    have dividesOne : multiplier ∣ 1 := ⟨divisor, by simpa [Nat.mul_comm] using unit.symm⟩
    exact factorLarge.not_ge (Nat.le_of_dvd (by decide) dividesOne)
  have imageSum : ∑ value ∈ scaled, value = σ 1 smaller * multiplier := by
    dsimp only [scaled]
    rw [Finset.sum_image (mul_left_injective₀ factorPos.ne').injOn]
    simp only [sigma_one_apply, Finset.sum_mul]
  have growth := Finset.sum_lt_sum_of_subset (f := fun value : ℕ => value) included
    (Nat.one_mem_divisors.mpr largePos.ne') missing (by decide : 0 < 1) (fun value _ _ => Nat.zero_le value)
  rw [imageSum, ← sigma_one_apply] at growth
  have castGrowth : (σ 1 smaller : ℚ) * multiplier < σ 1 (smaller * multiplier) := by
    exact_mod_cast growth
  have castPos : 0 < (smaller : ℚ) := by exact_mod_cast smallPos
  apply (div_lt_div_iff₀ castPos (by exact_mod_cast largePos)).mpr
  push_cast
  calc
    (σ 1 smaller : ℚ) * (smaller * multiplier) = ((σ 1 smaller : ℚ) * multiplier) * smaller := by ring
    _ < _ := mul_lt_mul_of_pos_right castGrowth castPos

theorem finite_of_bounded_prime_support {family : Set ℕ} {ratio : ℚ} (bound : ℕ)
    (same : ∀ number ∈ family, 0 < number ∧ (σ 1 number : ℚ) / number = ratio)
    (capped : ∀ number ∈ family, ∀ prime ∈ number.primeFactors, prime ≤ bound) : family.Finite := by
  classical
  by_contra! infinite
  let sequence : ℕ ↪ family := Set.Infinite.natEmbedding family infinite
  let vector (index : ℕ) (prime : Fin (bound + 1)) := (sequence index).val.factorization prime.val
  obtain ⟨earlier, later, ordered, comparable⟩ := wellQuasiOrdered_le vector
  have first := same _ (sequence earlier).property
  have second := same _ (sequence later).property
  have divides : (sequence earlier).val ∣ (sequence later).val := by
    apply (Nat.factorization_le_iff_dvd first.1.ne' second.1.ne').mp
    intro prime
    by_cases within : prime < bound + 1
    · exact comparable ⟨prime, within⟩
    · have absent : prime ∉ (sequence earlier).val.primeFactors := fun present =>
        within (Nat.lt_succ_of_le (capped _ (sequence earlier).property _ present))
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at absent
      rw [absent]
      exact Nat.zero_le _
  have distinct : (sequence earlier).val ≠ (sequence later).val := fun equal =>
    ordered.ne (sequence.injective (Subtype.ext equal))
  have impossible := abundancy_strict first.1 second.1 divides distinct
  rw [first.2, second.2] at impossible
  exact (lt_irrefl _ impossible)

private theorem integral_ratio {number : ℕ} (positive : 0 < number) :
    (σ 1 number : ℚ) / number = 13 / 2 ↔ 2 * σ 1 number = 13 * number := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr positive.ne') (by norm_num : (2 : ℚ) ≠ 0)]
  constructor
  · intro relation
    exact_mod_cast (show (2 : ℚ) * σ 1 number = 13 * (number : ℚ) by simpa [mul_comm] using relation)
  · intro relation
    exact_mod_cast (show σ 1 number * 2 = 13 * number by simpa [Nat.mul_comm] using relation)

theorem seven_perfect_iff {cofactor : ℕ} (free : ¬ 13 ∣ cofactor) :
    σ 1 (13 * cofactor) = 7 * (13 * cofactor) ↔ 2 * σ 1 cofactor = 13 * cofactor := by
  have prime : Nat.Prime 13 := by decide
  have value : σ 1 13 = 14 := by rw [sigma_one_apply]; decide
  rw [isMultiplicative_sigma.map_mul_of_coprime (prime.coprime_iff_not_dvd.mpr free), value]
  omega

private theorem cofactor_balance {exponent cofactor : ℕ} (free : ¬ 13 ∣ cofactor) :
    2 * σ 1 (13 ^ exponent * cofactor) = 13 * (13 ^ exponent * cofactor) ↔
    (13 ^ (exponent + 1) - 1) * σ 1 cofactor = (13 ^ (exponent + 1) - 1) * (6 * cofactor) + 6 * cofactor := by
  have prime : Nat.Prime 13 := by decide
  have coprime := (prime.coprime_iff_not_dvd.mpr free).pow_left exponent
  have product : σ 1 (13 ^ exponent * cofactor) = σ 1 (13 ^ exponent) * σ 1 cofactor :=
    isMultiplicative_sigma.map_mul_of_coprime coprime
  let gap := 13 ^ (exponent + 1) - 1
  have geom : σ 1 (13 ^ exponent) * 12 = gap := by
    simpa only [sigma_one_apply_prime_pow prime, gap, show (13 : ℕ) - 1 = 12 by decide] using
      (geom_sum_mul_of_one_le (by decide : 1 ≤ (13 : ℕ)) (exponent + 1))
  have successor : gap + 1 = 13 ^ (exponent + 1) := Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide) _))
  have left : 6 * (2 * σ 1 (13 ^ exponent * cofactor)) = gap * σ 1 cofactor := by
    rw [product, ← geom]
    ring
  have right : 6 * (13 * (13 ^ exponent * cofactor)) = gap * (6 * cofactor) + 6 * cofactor := calc
    _ = 13 ^ (exponent + 1) * (6 * cofactor) := by rw [pow_succ]; ring
    _ = _ := by rw [← successor]; ring
  change _ ↔ gap * σ 1 cofactor = gap * (6 * cofactor) + 6 * cofactor
  rw [← left, ← right]
  omega

theorem excess_iff {exponent cofactor : ℕ} (positive : 0 < cofactor) (free : ¬ 13 ∣ cofactor) :
    2 * σ 1 (13 ^ exponent * cofactor) = 13 * (13 ^ exponent * cofactor) ↔
    ∃ excess : ℕ, 0 < excess ∧ σ 1 cofactor = 6 * cofactor + excess ∧
      (13 ^ (exponent + 1) - 1) * excess = 6 * cofactor := by
  rw [cofactor_balance free]
  let gap := 13 ^ (exponent + 1) - 1
  constructor
  swap
  · rintro ⟨excess, _, split, equation⟩
    rw [split, Nat.mul_add, equation]
  intro identity
  change gap * σ 1 cofactor = gap * (6 * cofactor) + 6 * cofactor at identity
  have above : 6 * cofactor < σ 1 cofactor := by
    by_contra! below
    have tooSmall := Nat.mul_le_mul_left gap below
    omega
  let excess := σ 1 cofactor - 6 * cofactor
  have split : σ 1 cofactor = 6 * cofactor + excess := by dsimp [excess]; omega
  refine ⟨excess, Nat.sub_pos_of_lt above, split, ?_⟩
  change gap * excess = 6 * cofactor
  have expanded : gap * (6 * cofactor) + gap * excess = gap * (6 * cofactor) + 6 * cofactor :=
    (Nat.mul_add gap (6 * cofactor) excess).symm.trans ((congrArg (gap * ·) split.symm).trans identity)
  exact Nat.add_left_cancel expanded

theorem bounds_necessary (finite : {number : ℕ | 0 < number ∧ (σ 1 number : ℚ) / number = 13 / 2}.Finite) :
    H1 ∧ H2 := by
  obtain ⟨bound, ceiling⟩ := finite.bddAbove
  have bounded {number : ℕ} (positive : 0 < number) (balance : 2 * σ 1 number = 13 * number) : number ≤ bound :=
    ceiling (show number ∈ {value : ℕ | 0 < value ∧ (σ 1 value : ℚ) / value = 13 / 2} from
      ⟨positive, (integral_ratio positive).mpr balance⟩)
  constructor
  · refine ⟨bound, ?_⟩
    intro cofactor positive free seven prime member
    exact (Nat.le_of_dvd positive (Nat.mem_primeFactors.mp member).2.1).trans (bounded positive ((seven_perfect_iff free).mp seven))
  · refine ⟨bound, ?_⟩
    intro exponent cofactor excess _ positive free excessPos split identity prime member
    have balance := (excess_iff (exponent := exponent) positive free).mpr ⟨excess, excessPos, split, identity⟩
    have productPos : 0 < 13 ^ exponent * cofactor := Nat.mul_pos (pow_pos (by decide) _) positive
    exact (Nat.le_of_dvd positive (Nat.mem_primeFactors.mp member).2.1).trans
      ((Nat.le_of_dvd productPos (dvd_mul_left cofactor (13 ^ exponent))).trans (bounded productPos balance))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160678.main := by
  rintro ⟨firstBound, firstCase⟩ ⟨secondBound, secondCase⟩
  apply finite_of_bounded_prime_support (ratio := 13 / 2) (max firstBound (max 13 secondBound))
  · intro number member
    exact ⟨member.1, by simpa only [sigma_one_apply] using member.2⟩
  intro number member prime primeIn
  obtain ⟨positive, ratio⟩ := member
  have balance := (integral_ratio positive).mp (by simpa only [sigma_one_apply] using ratio)
  have primeThirteen : Nat.Prime 13 := by decide
  by_cases divisible : 13 ∣ number
  · let exponent := number.factorization 13
    let cofactor := ordCompl[13] number
    have product : 13 ^ exponent * cofactor = number := Nat.ordProj_mul_ordCompl_eq_self number 13
    have cofactorPos := Nat.ordCompl_pos 13 positive.ne'
    have free := Nat.not_dvd_ordCompl primeThirteen positive.ne'
    obtain ⟨excess, excessPos, split, identity⟩ := (excess_iff (exponent := exponent) cofactorPos free).mp (by rwa [product])
    have primeData := Nat.mem_primeFactors.mp primeIn
    rw [← product] at primeData
    rcases primeData.1.dvd_mul.mp primeData.2.1 with powerFactor | cofactorFactor
    · have equal := (Nat.prime_dvd_prime_iff_eq primeData.1 primeThirteen).mp (primeData.1.dvd_of_dvd_pow powerFactor)
      rw [equal]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · have bound := secondCase exponent cofactor excess (primeThirteen.factorization_pos_of_dvd positive.ne' divisible)
        cofactorPos free excessPos split identity prime (Nat.mem_primeFactors.mpr ⟨primeData.1, cofactorFactor, cofactorPos.ne'⟩)
      exact bound.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (firstCase number positive divisible ((seven_perfect_iff divisible).mpr balance) prime primeIn).trans (le_max_left _ _)

end OMA.R_oeis_a160678_R1
