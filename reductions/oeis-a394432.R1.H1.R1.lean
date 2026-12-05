import OMAReductions.R_oeis_a394432_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Factorization.PrimePow

namespace OMA.R_oeis_a394432_R1_H1_R1

open OMA.S_oeis_a394432

def H1 : Prop := ∀ number level : ℕ, 3 ≤ number → Odd number → 0 < level →
  ((2 ^ level : ℕ) : ℝ) < threshold number → threshold number ≤ ((2 ^ (level + 1) : ℕ) : ℝ) →
  (∀ prime : ℕ, prime.Prime → Odd prime → prime < 2 ^ (padicValNat 2 (number + 1) + padicValNat 2 (number - 1)) →
    number.Coprime prime → (orderOf (number : ZMod prime) : ℝ) < threshold number →
    2 ^ (padicValNat 2 (number + 1) + padicValNat 2 (number - 1)) * orderOf (number : ZMod prime) <
      2 * prime ^ (padicValNat prime (number ^ orderOf (number : ZMod prime) - 1) + 1)) →
  ∃ candidate : ℕ, 0 < candidate ∧ candidate < 2 ^ (padicValNat 2 (number + 1) + padicValNat 2 (number - 1) + level) ∧
    number.Coprime candidate ∧ threshold number ≤ (orderOf (number : ZMod candidate) : ℝ)

def H2 : Prop := ∀ number left right : ℕ, 3 ≤ number → 1 < left → 1 < right → left.Coprime right →
  number.Coprime (left * right) →
  (orderOf (number : ZMod left) : ℝ) < threshold number → (orderOf (number : ZMod right) : ℝ) < threshold number →
  threshold number ≤ ((Nat.lcm (orderOf (number : ZMod left)) (orderOf (number : ZMod right))) : ℝ) →
  ¬ IsPrimePow (Nat.lcm (orderOf (number : ZMod left)) (orderOf (number : ZMod right))) →
  (∀ prime smaller : ℕ, prime.Prime → prime ∣ smaller → left * right = prime * smaller →
    Nat.lcm (orderOf (number : ZMod left)) (orderOf (number : ZMod right)) = prime * orderOf (number : ZMod smaller)) →
  ∃ candidate : ℕ, 0 < candidate ∧ candidate < left * right ∧ number.Coprime candidate ∧
    threshold number ≤ (orderOf (number : ZMod candidate) : ℝ)

theorem period_iff (number modulus period : ℕ) :
    (number : ZMod modulus) ^ period = 1 ↔ 1 ≡ number ^ period [MOD modulus] := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

theorem square_has_odd_prime {base : ℕ} (large : 1 < base) : ∃ prime : ℕ, prime.Prime ∧ Odd prime ∧ prime ∣ base ^ 2 + 1 := by
  have residues : base ^ 2 % 4 = 0 ∨ base ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have bound := Nat.mod_lt base (by decide : 0 < 4)
    interval_cases (base % 4) <;> decide
  have squareLarge : 3 < base ^ 2 := by nlinarith [Nat.pow_le_pow_left (show 2 ≤ base by omega) 2]
  have oddFactor (value : ℕ) (big : 1 < value) (odd : value % 2 = 1) (divides : value ∣ base ^ 2 + 1) :
      ∃ prime : ℕ, prime.Prime ∧ Odd prime ∧ prime ∣ base ^ 2 + 1 := by
    obtain ⟨prime, primeProof, part⟩ := Nat.exists_prime_and_dvd (show value ≠ 1 by omega)
    refine ⟨prime, primeProof, primeProof.odd_of_ne_two ?_, part.trans divides⟩
    rintro rfl
    exact (Nat.odd_iff.mpr odd).not_two_dvd_nat part
  rcases residues with residue | residue
  · exact oddFactor _ (by omega) (by omega) (dvd_refl _)
  · apply oddFactor ((base ^ 2 + 1) / 2) (by omega) (by omega)
    exact ⟨2, by omega⟩

theorem odd_prime_order {number : ℕ} (large : 1 < number) (level : ℕ) :
    ∃ prime : ℕ, prime.Prime ∧ Odd prime ∧ number.Coprime prime ∧
      prime ∣ number ^ (2 ^ (level + 1)) + 1 ∧ orderOf (number : ZMod prime) = 2 ^ (level + 2) := by
  obtain ⟨prime, primeProof, odd, factor⟩ := square_has_odd_prime (base := number ^ (2 ^ level))
    (one_lt_pow₀ large (by positivity))
  have factor' : prime ∣ number ^ (2 ^ (level + 1)) + 1 := by simpa [pow_succ 2 level, pow_mul] using factor
  have exponentPositive : 0 < 2 ^ (level + 1) := by positivity
  have coprime : number.Coprime prime := by
    apply (primeProof.coprime_iff_not_dvd.mpr _).symm
    intro divides
    have full := divides.trans (dvd_pow_self number exponentPositive.ne')
    exact primeProof.not_dvd_one ((Nat.dvd_add_iff_right full).mpr factor')
  have zero := (ZMod.natCast_eq_zero_iff _ prime).mpr factor'
  push_cast at zero
  have minus : (number : ZMod prime) ^ (2 ^ (level + 1)) = -1 := by linear_combination zero
  have two : (2 : ZMod prime) ≠ 0 := by
    intro equalsZero
    have divides := (ZMod.natCast_eq_zero_iff 2 prime).mp equalsZero
    have bound := Nat.le_of_dvd (by decide : 0 < 2) divides
    have same : prime = 2 := by have := primeProof.two_le; omega
    exact odd.not_two_dvd_nat (by rw [same])
  refine ⟨prime, primeProof, odd, coprime, factor', orderOf_eq_prime_pow ?_ ?_⟩
  · intro one
    apply two
    linear_combination minus - one
  · rw [show level + 2 = (level + 1) + 1 by omega, pow_succ 2 (level + 1), pow_mul, minus]
    norm_num

theorem least_exists {number : ℕ} (large : 1 < number) : ∃ modulus, IsTerm number modulus := by
  classical
  obtain ⟨level, high⟩ := exists_nat_gt (threshold number)
  obtain ⟨prime, primeProof, _, coprime, _, order⟩ := odd_prime_order large level
  have bound : level ≤ 2 ^ (level + 2) := (Nat.lt_two_pow_self (n := level)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have existsMod : ∃ modulus : ℕ, 0 < modulus ∧ number.Coprime modulus ∧ threshold number ≤ (orderOf (number : ZMod modulus) : ℝ) :=
    ⟨prime, primeProof.pos, coprime, by rw [order]; exact high.le.trans (by exact_mod_cast bound)⟩
  exact ⟨Nat.find existsMod, Nat.find_spec existsMod, fun modulus member => Nat.find_min' existsMod member⟩

theorem threshold_gt_two {number : ℕ} (large : 3 ≤ number) : 2 < threshold number := by
  have largeReal : (3 : ℝ) ≤ number := by exact_mod_cast large
  have bigger : (2 : ℝ) ^ 3 < (number : ℝ) ^ 2 := by nlinarith [sq_nonneg ((number : ℝ) - 3)]
  have logs := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : 0 < (2 : ℝ) ^ 3) bigger
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at logs
  norm_num at logs
  unfold threshold
  nlinarith [sq_nonneg (Real.logb 2 (number : ℝ) - 3 / 2)]

theorem binary_bracket {bound : ℝ} (large : 2 < bound) :
    ∃ level : ℕ, 0 < level ∧ ((2 ^ level : ℕ) : ℝ) < bound ∧ bound ≤ ((2 ^ (level + 1) : ℕ) : ℝ) := by
  classical
  obtain ⟨index, above⟩ := exists_nat_gt bound
  have existsLevel : ∃ level : ℕ, bound ≤ ((2 ^ level : ℕ) : ℝ) :=
    ⟨index, above.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := index)).le)⟩
  have atLeast : 2 ≤ Nat.find existsLevel := by
    have reached := Nat.find_spec existsLevel
    by_contra! tooSmall
    interval_cases (Nat.find existsLevel) <;> norm_num at reached <;> linarith
  obtain ⟨level, equality⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find existsLevel ≠ 0 by omega)
  refine ⟨level, by omega, lt_of_not_ge (Nat.find_min existsLevel (show level < Nat.find existsLevel by omega)), ?_⟩
  change bound ≤ ((2 ^ level.succ : ℕ) : ℝ)
  rw [← equality]
  exact Nat.find_spec existsLevel

theorem binary_cutoff {number level : ℕ} (large : 1 < number) (odd : Odd number) (positive : 0 < level) :
    let cut := padicValNat 2 (number + 1) + padicValNat 2 (number - 1) + level
    orderOf (number : ZMod (2 ^ cut)) = 2 ^ (level + 1) ∧
      ∀ exponent : ℕ, exponent < cut → orderOf (number : ZMod (2 ^ exponent)) ≤ 2 ^ level := by
  dsimp only
  let cut := padicValNat 2 (number + 1) + padicValNat 2 (number - 1) + level
  have valuation (step : ℕ) (stepPositive : 0 < step) :
      padicValNat 2 (number ^ (2 ^ step) - 1) + 1 = padicValNat 2 (number + 1) + padicValNat 2 (number - 1) + step := by
    simpa only [padicValNat.prime_pow] using padicValNat.pow_two_sub_one large odd.not_two_dvd_nat
      (by positivity : (2 : ℕ) ^ step ≠ 0) (Nat.even_pow.mpr ⟨by decide, stepPositive.ne'⟩)
  have criterion (exponent step : ℕ) : (number : ZMod (2 ^ exponent)) ^ (2 ^ step) = 1 ↔
      exponent ≤ padicValNat 2 (number ^ (2 ^ step) - 1) := by
    have big : 1 < number ^ (2 ^ step) := one_lt_pow₀ large (by positivity)
    rw [period_iff, Nat.modEq_iff_dvd' big.le, padicValNat_dvd_iff_le (show number ^ (2 ^ step) - 1 ≠ 0 by omega)]
  have first := valuation level positive
  have following := valuation (level + 1) (by omega)
  change orderOf (number : ZMod (2 ^ cut)) = 2 ^ (level + 1) ∧ ∀ exponent < cut, orderOf (number : ZMod (2 ^ exponent)) ≤ 2 ^ level
  constructor
  · apply orderOf_eq_prime_pow
    · rw [criterion]; dsimp [cut]; omega
    · rw [criterion]; dsimp [cut]; omega
  · intro exponent below
    apply Nat.le_of_dvd (by positivity)
    apply orderOf_dvd_of_pow_eq_one
    rw [criterion]
    dsimp [cut] at below
    omega

theorem divisor_order {smaller modulus : ℕ} (number : ℕ) (divides : smaller ∣ modulus) :
    orderOf (number : ZMod smaller) ∣ orderOf (number : ZMod modulus) := by
  apply orderOf_dvd_of_pow_eq_one
  apply (period_iff _ _ _).mpr
  exact ((period_iff _ _ _).mp (pow_orderOf_eq_one (number : ZMod modulus))).of_dvd divides

theorem binary_minimum {number exponent level : ℕ} (large : 1 < number) (odd : Odd number) (levelPos : 0 < level)
    (bottom : ((2 ^ level : ℕ) : ℝ) < threshold number) (top : threshold number ≤ ((2 ^ (level + 1) : ℕ) : ℝ))
    (term : IsTerm number (2 ^ exponent)) : exponent = padicValNat 2 (number + 1) + padicValNat 2 (number - 1) + level := by
  let cut := padicValNat 2 (number + 1) + padicValNat 2 (number - 1) + level
  have first := binary_cutoff large odd levelPos
  have reaches : threshold number ≤ (orderOf (number : ZMod (2 ^ cut)) : ℝ) := by rw [first.1]; exact top
  have upper : 2 ^ exponent ≤ 2 ^ cut := term.2 ⟨by positivity, (Nat.coprime_two_right.mpr odd).pow_right cut, reaches⟩
  apply le_antisymm
  · by_contra! wrong
    exact (not_lt_of_ge upper) (Nat.pow_lt_pow_right (by decide) wrong)
  · by_contra! smaller
    have cap : (orderOf (number : ZMod (2 ^ exponent)) : ℝ) ≤ ((2 ^ level : ℕ) : ℝ) := by exact_mod_cast first.2 exponent smaller
    exact (not_lt_of_ge (term.1.2.2.trans cap)) bottom

theorem prime_period_pos {number prime : ℕ} (hp : prime.Prime) (unit : number.Coprime prime) :
    0 < orderOf (number : ZMod prime) := by
  let : NeZero prime := ⟨hp.ne_zero⟩
  rw [← ZMod.coe_unitOfCoprime number unit, orderOf_units]
  exact orderOf_pos _

theorem odd_power_order {number prime : ℕ} (large : 1 < number) (hp : prime.Prime) (odd : Odd prime)
    (unit : number.Coprime prime) (level : ℕ) :
    let period := orderOf (number : ZMod prime)
    let height := padicValNat prime (number ^ period - 1)
    orderOf (number : ZMod (prime ^ (height + (level + 1)))) = period * prime ^ (level + 1) := by
  let : Fact prime.Prime := ⟨hp⟩
  let period := orderOf (number : ZMod prime)
  let height := padicValNat prime (number ^ period - 1)
  let modulus := prime ^ (height + (level + 1))
  change orderOf (number : ZMod modulus) = period * prime ^ (level + 1)
  have periodPos : 0 < period := prime_period_pos hp unit
  have baseBig : 1 < number ^ period := one_lt_pow₀ large periodPos.ne'
  have divides : prime ∣ number ^ period - 1 := (Nat.modEq_iff_dvd' baseBig.le).mp
    ((period_iff _ _ _).mp (pow_orderOf_eq_one (number : ZMod prime)))
  have notDivides : ¬prime ∣ number ^ period := fun part => (hp.coprime_iff_not_dvd.mp unit.symm) (hp.dvd_of_dvd_pow part)
  have valuation (step : ℕ) : padicValNat prime ((number ^ period) ^ (prime ^ step) - 1) = height + step := by
    simpa only [one_pow, padicValNat.prime_pow, height] using padicValNat.pow_sub_pow (p := prime) odd baseBig divides notDivides
      (n := prime ^ step) (pow_ne_zero _ hp.ne_zero)
  have criterion (step : ℕ) : ((number ^ period : ℕ) : ZMod modulus) ^ (prime ^ step) = 1 ↔ height + (level + 1) ≤ height + step := by
    have big := one_lt_pow₀ baseBig (pow_ne_zero step hp.ne_zero)
    rw [period_iff, Nat.modEq_iff_dvd' big.le]
    change prime ^ (height + (level + 1)) ∣ (number ^ period) ^ (prime ^ step) - 1 ↔ _
    rw [padicValNat_dvd_iff_le (show (number ^ period) ^ (prime ^ step) - 1 ≠ 0 by omega), valuation]
  have ord : orderOf (((number ^ period : ℕ) : ZMod modulus)) = prime ^ (level + 1) :=
    orderOf_eq_prime_pow (fun eq => by have := (criterion level).mp eq; omega) ((criterion (level + 1)).mpr le_rfl)
  have periodDvd : period ∣ orderOf (number : ZMod modulus) := divisor_order number (dvd_pow_self prime (by omega : height + (level + 1) ≠ 0))
  rw [Nat.cast_pow] at ord
  calc
    orderOf (number : ZMod modulus) = (orderOf (number : ZMod modulus) / period) * period := (Nat.div_mul_cancel periodDvd).symm
    _ = prime ^ (level + 1) * period := by rw [← orderOf_pow_of_dvd (x := (number : ZMod modulus)) periodPos.ne' periodDvd, ord]
    _ = period * prime ^ (level + 1) := Nat.mul_comm _ _

theorem scaled_bracket {prime period : ℕ} (base : 1 < prime) (positive : 0 < period) {bound : ℝ} (short : (period : ℝ) < bound) :
    ∃ level : ℕ, ((period * prime ^ level : ℕ) : ℝ) < bound ∧ bound ≤ ((period * prime ^ (level + 1) : ℕ) : ℝ) := by
  classical
  obtain ⟨index, high⟩ := exists_nat_gt bound
  have indexBound : index ≤ period * prime ^ index := calc
    index ≤ 2 ^ index := Nat.lt_two_pow_self.le
    _ ≤ prime ^ index := Nat.pow_le_pow_left base index
    _ ≤ period * prime ^ index := by simpa using Nat.mul_le_mul_right (prime ^ index) positive
  have reaches : ∃ level : ℕ, bound ≤ ((period * prime ^ level : ℕ) : ℝ) := ⟨index, high.le.trans (by exact_mod_cast indexBound)⟩
  have nonzero : Nat.find reaches ≠ 0 := by
    intro zero
    have value : bound ≤ ((period * prime ^ Nat.find reaches : ℕ) : ℝ) := Nat.find_spec reaches
    rw [zero, pow_zero, mul_one] at value
    exact (not_lt_of_ge value) short
  obtain ⟨level, equality⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  refine ⟨level, lt_of_not_ge (Nat.find_min reaches (show level < Nat.find reaches by omega)), ?_⟩
  change bound ≤ ((period * prime ^ level.succ : ℕ) : ℝ)
  rw [← equality]
  exact Nat.find_spec reaches

theorem odd_power_precedes {number prime level : ℕ} (large : 1 < number) (hp : prime.Prime) (odd : Odd prime)
    (unit : number.Coprime prime) (short : (orderOf (number : ZMod prime) : ℝ) < threshold number)
    (top : threshold number ≤ ((2 ^ (level + 1) : ℕ) : ℝ))
    (margin : 2 * prime ^ (padicValNat prime (number ^ orderOf (number : ZMod prime) - 1) + 1) ≤
      2 ^ (padicValNat 2 (number + 1) + padicValNat 2 (number - 1)) * orderOf (number : ZMod prime)) :
    ∃ candidate : ℕ, 0 < candidate ∧ candidate < 2 ^ (padicValNat 2 (number + 1) + padicValNat 2 (number - 1) + level) ∧
      number.Coprime candidate ∧ threshold number ≤ (orderOf (number : ZMod candidate) : ℝ) := by
  let period := orderOf (number : ZMod prime)
  let height := padicValNat prime (number ^ period - 1)
  let scale := 2 ^ (padicValNat 2 (number + 1) + padicValNat 2 (number - 1))
  obtain ⟨step, before, reaches⟩ := scaled_bracket hp.one_lt (prime_period_pos hp unit) short
  let candidate := prime ^ (height + (step + 1))
  have ord : orderOf (number : ZMod candidate) = period * prime ^ (step + 1) := odd_power_order large hp odd unit step
  refine ⟨candidate, pow_pos hp.pos _, ?_, unit.pow_right _, by rw [ord]; exact reaches⟩
  have prior : period * prime ^ step < 2 ^ (level + 1) := by exact_mod_cast before.trans_le top
  have scalePos : 0 < scale := pow_pos (by decide) _
  have size : 2 * candidate < 2 * (scale * 2 ^ level) := calc
    2 * candidate = (2 * prime ^ (height + 1)) * prime ^ step := by
      dsimp only [candidate]; rw [show height + (step + 1) = (height + 1) + step by omega, pow_add]; ac_rfl
    _ ≤ (scale * period) * prime ^ step := Nat.mul_le_mul_right _ margin
    _ = scale * (period * prime ^ step) := Nat.mul_assoc _ _ _
    _ < scale * 2 ^ (level + 1) := Nat.mul_lt_mul_of_pos_left prior scalePos
    _ = 2 * (scale * 2 ^ level) := by rw [pow_succ]; ac_rfl
  rw [pow_add]
  change candidate < scale * 2 ^ level
  omega

theorem four_progressions {number : ℕ} (large : 3 ≤ number) (modEight : number % 8 = 1 ∨ number % 8 = 7)
    (modNine : number % 9 = 2 ∨ number % 9 = 5) (exponent : ℕ) : ¬ IsTerm number (2 ^ exponent) := by
  have odd : Odd number := Nat.odd_iff.mpr (by omega)
  have residue : number % 3 = 2 := by omega
  have unit : number.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have cast : (number : ZMod 3) = ((2 : ℕ) : ZMod 3) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
  have period : orderOf (number : ZMod 3) = 2 := by rw [cast]; exact orderOf_eq_prime (by decide) (by decide)
  have plus : number + 1 ≠ 0 := by omega
  have minus : number - 1 ≠ 0 := by omega
  have first : 1 ≤ padicValNat 2 (number + 1) := (padicValNat_dvd_iff_le plus).mp (by norm_num; omega)
  have second : 1 ≤ padicValNat 2 (number - 1) := (padicValNat_dvd_iff_le minus).mp (by norm_num; omega)
  have valuation : 4 ≤ padicValNat 2 (number + 1) + padicValNat 2 (number - 1) := by
    rcases modEight with low | high
    · have more : 3 ≤ padicValNat 2 (number - 1) := (padicValNat_dvd_iff_le minus).mp (by norm_num; omega)
      omega
    · have more : 3 ≤ padicValNat 2 (number + 1) := (padicValNat_dvd_iff_le plus).mp (by norm_num; omega)
      omega
  have scale : 16 ≤ 2 ^ (padicValNat 2 (number + 1) + padicValNat 2 (number - 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) valuation
  have squares : number ^ 2 % 9 = 4 ∨ number ^ 2 % 9 = 7 := by
    rw [Nat.pow_mod]
    rcases modNine with value | value <;> rw [value] <;> decide
  have nonzero : number ^ 2 - 1 ≠ 0 := by have := Nat.pow_le_pow_left large 2; omega
  have height : padicValNat 3 (number ^ 2 - 1) = 1 := by
    have lower : 1 ≤ padicValNat 3 (number ^ 2 - 1) := (padicValNat_dvd_iff_le nonzero).mp (by norm_num; omega)
    have upper : ¬2 ≤ padicValNat 3 (number ^ 2 - 1) := by
      intro twice
      have nine : 9 ∣ number ^ 2 - 1 := (padicValNat_dvd_iff_le nonzero).mpr twice
      omega
    omega
  intro term
  obtain ⟨level, positive, bottom, top⟩ := binary_bracket (threshold_gt_two large)
  have location := binary_minimum (by omega) odd positive bottom top term
  have short : (orderOf (number : ZMod 3) : ℝ) < threshold number := by rw [period]; exact threshold_gt_two large
  obtain ⟨candidate, pos, prior, coprime, meets⟩ := odd_power_precedes (by omega) Nat.prime_three (by decide) unit short top
    (by rw [period, height]; omega)
  rw [← location] at prior
  exact (not_le_of_gt prior) (term.2 ⟨pos, coprime, meets⟩)

theorem crt_order (number : ℕ) {left right : ℕ} (coprime : left.Coprime right) :
    orderOf (number : ZMod (left * right)) = Nat.lcm (orderOf (number : ZMod left)) (orderOf (number : ZMod right)) := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [period_iff, ← Nat.modEq_and_modEq_iff_modEq_mul coprime]
    exact ⟨(period_iff _ _ _).mp (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)),
      (period_iff _ _ _).mp (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _))⟩
  · exact Nat.lcm_dvd (divisor_order number (Nat.dvd_mul_right left right))
      (divisor_order number (Nat.dvd_mul_left right left))

theorem lift_period {number prime smaller period : ℕ} (divides : prime ∣ smaller)
    (returns : (number : ZMod smaller) ^ period = 1) : (number : ZMod (prime * smaller)) ^ (period * prime) = 1 := by
  have diff : (smaller : ℤ) ∣ (number : ℤ) ^ period - 1 := by
    simpa using Nat.modEq_iff_dvd.mp ((period_iff _ _ _).mp returns)
  have primeInt : (prime : ℤ) ∣ smaller := by exact_mod_cast divides
  have sumPart := dvd_geom_sum₂_self (n := prime) (x := (number : ℤ) ^ period) (y := 1) (primeInt.trans diff)
  have together := mul_dvd_mul sumPart diff
  rw [geom_sum₂_mul] at together
  rw [period_iff, Nat.modEq_iff_dvd]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_one, pow_mul, one_pow] using together

theorem smaller_fails {number modulus candidate : ℕ} (term : IsTerm number modulus)
    (positive : 0 < candidate) (below : candidate < modulus) (unit : number.Coprime candidate) :
    (orderOf (number : ZMod candidate) : ℝ) < threshold number := by
  by_contra! reaches
  exact (not_le_of_gt below) (term.2 ⟨positive, unit, reaches⟩)

theorem repeated_prime_lift {number prime smaller : ℕ} (primeProof : prime.Prime) (divides : prime ∣ smaller)
    (term : IsTerm number (prime * smaller)) : orderOf (number : ZMod (prime * smaller)) = prime * orderOf (number : ZMod smaller) := by
  have smallerPositive : 0 < smaller := by
    have productPositive := term.1.1
    change 0 < prime * smaller at productPositive
    exact Nat.pos_of_mul_pos_left productPositive
  have proper : smaller < prime * smaller := by simpa using Nat.mul_lt_mul_of_pos_right primeProof.one_lt smallerPositive
  have dividesProduct := Nat.dvd_mul_left smaller prime
  have lower := smaller_fails term smallerPositive proper (term.1.2.1.of_dvd_right dividesProduct)
  have increase : orderOf (number : ZMod smaller) < orderOf (number : ZMod (prime * smaller)) := by
    exact_mod_cast lower.trans_le term.1.2.2
  have smallDvd := divisor_order number dividesProduct
  have positiveOrder := Nat.pos_of_dvd_of_pos smallDvd (Nat.zero_le _ |>.trans_lt increase)
  have bigDvd := orderOf_dvd_of_pow_eq_one (lift_period divides (pow_orderOf_eq_one (number : ZMod smaller)))
  obtain ⟨scale, shape⟩ := smallDvd
  rw [shape] at bigDvd
  have part := Nat.dvd_of_mul_dvd_mul_left positiveOrder bigDvd
  have scaleBig : scale ≠ 1 := by rintro rfl; rw [shape, mul_one] at increase; exact lt_irrefl _ increase
  rw [shape, (primeProof.eq_one_or_self_of_dvd scale part).resolve_left scaleBig, Nat.mul_comm]

theorem mixed_period {left right : ℕ} {bound : ℝ} (leftShort : (left : ℝ) < bound)
    (rightShort : (right : ℝ) < bound) (joint : bound ≤ (Nat.lcm left right : ℝ)) : ¬ IsPrimePow (Nat.lcm left right) := by
  intro power
  obtain ⟨prime, exponent, primeProof, _, value⟩ := (isPrimePow_nat_iff _).mp power
  have leftFactor := Nat.dvd_lcm_left left right
  have rightFactor := Nat.dvd_lcm_right left right
  rw [← value] at leftFactor rightFactor
  obtain ⟨leftLevel, _, leftEq⟩ := (Nat.dvd_prime_pow primeProof).mp leftFactor
  obtain ⟨rightLevel, _, rightEq⟩ := (Nat.dvd_prime_pow primeProof).mp rightFactor
  rcases le_total leftLevel rightLevel with below | below
  · have divides : left ∣ right := by rw [leftEq, rightEq]; exact pow_dvd_pow _ below
    have same : Nat.lcm left right = right := Nat.dvd_antisymm (Nat.lcm_dvd divides (dvd_refl _)) (Nat.dvd_lcm_right _ _)
    rw [same] at joint
    exact (not_lt_of_ge joint) rightShort
  · have divides : right ∣ left := by rw [leftEq, rightEq]; exact pow_dvd_pow _ below
    have same : Nat.lcm left right = left := Nat.dvd_antisymm (Nat.lcm_dvd (dvd_refl _) divides) (Nat.dvd_lcm_left _ _)
    rw [same] at joint
    exact (not_lt_of_ge joint) leftShort

theorem two_base : IsTerm 2 1 := by
  refine ⟨⟨by decide, by decide, ?_⟩, fun modulus member => member.1⟩
  have unit : ((2 : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [unit, orderOf_one]
  norm_num [threshold, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

theorem main : H1 → H2 → OMA.R_oeis_a394432_R1.H1 := by
  intro binary mixed
  refine ⟨two_base, ?_⟩
  intro number large
  obtain ⟨modulus, minTerm⟩ := least_exists (number := number) (by omega)
  refine ⟨modulus, ?_⟩
  have classify : ∀ modulus : ℕ, IsTerm number modulus → ∃ prime exponent : ℕ, IsTerm number modulus ∧
      prime.Prime ∧ Odd prime ∧ 0 < exponent ∧ modulus = prime ^ exponent := by
    apply Nat.recOnPosPrimePosCoprime
    · intro prime exponent primeProof positive term
      by_cases two : prime = 2
      · subst prime
        obtain ⟨level, levelPos, bottom, top⟩ := binary_bracket (threshold_gt_two large)
        have odd := Nat.coprime_two_right.mp (term.1.2.1.of_dvd_right (dvd_pow_self 2 positive.ne'))
        let cut := padicValNat 2 (number + 1) + padicValNat 2 (number - 1) + level
        have location : exponent = cut := binary_minimum (by omega) odd levelPos bottom top term
        have earlier : ∃ candidate : ℕ, 0 < candidate ∧ candidate < 2 ^ cut ∧ number.Coprime candidate ∧
            threshold number ≤ (orderOf (number : ZMod candidate) : ℝ) := by
          by_contra missing
          apply missing
          apply binary number level large odd levelPos bottom top
          intro test testPrime testOdd _ testUnit testShort
          by_contra! enough
          exact missing (odd_power_precedes (by omega) testPrime testOdd testUnit testShort top enough)
        obtain ⟨candidate, pos, before, unit, meets⟩ := earlier
        have prior : candidate < 2 ^ exponent := location ▸ before
        exact ((not_le_of_gt prior) (term.2 ⟨pos, unit, meets⟩)).elim
      · exact ⟨prime, exponent, term, primeProof, primeProof.odd_of_ne_two two, positive, rfl⟩
    · intro term
      exact (Nat.lt_irrefl 0 term.1.1).elim
    · intro term
      have unit : (number : ZMod 1) = 1 := Subsingleton.elim _ _
      have reaches : threshold number ≤ (orderOf (number : ZMod 1) : ℝ) := term.1.2.2
      rw [unit, orderOf_one] at reaches
      have big := threshold_gt_two large
      norm_num at reaches
      linarith
    · intro left right leftBig rightBig coprime _ _ term
      have leftBelow : left < left * right := by simpa using Nat.mul_lt_mul_of_pos_left rightBig (show 0 < left by omega)
      have rightBelow : right < left * right := by simpa using Nat.mul_lt_mul_of_pos_right leftBig (show 0 < right by omega)
      have unit := term.1.2.1
      have leftShort := smaller_fails term (by omega) leftBelow (unit.of_dvd_right (Nat.dvd_mul_right _ _))
      have rightShort := smaller_fails term (by omega) rightBelow (unit.of_dvd_right (Nat.dvd_mul_left _ _))
      have ct := crt_order number coprime
      have joint : threshold number ≤ ((Nat.lcm (orderOf (number : ZMod left)) (orderOf (number : ZMod right))) : ℝ) := ct ▸ term.1.2.2
      have lifts (prime smaller : ℕ) (hp : prime.Prime) (divides : prime ∣ smaller) (form : left * right = prime * smaller) :
          Nat.lcm (orderOf (number : ZMod left)) (orderOf (number : ZMod right)) = prime * orderOf (number : ZMod smaller) := by
        rw [← ct, form]
        exact repeated_prime_lift hp divides (form ▸ term)
      obtain ⟨candidate, pos, before, unit', meets⟩ := mixed number left right large leftBig rightBig coprime unit leftShort rightShort joint
        (mixed_period leftShort rightShort joint) lifts
      exact ((not_le_of_gt before) (term.2 ⟨pos, unit', meets⟩)).elim
  exact classify modulus minTerm

theorem earlier_from_original {number modulus : ℕ} (original : OMA.R_oeis_a394432_R1.H1) (large : 3 ≤ number)
    (positive : 0 < modulus) (coprime : number.Coprime modulus) (reaches : threshold number ≤ (orderOf (number : ZMod modulus) : ℝ))
    (excluded : ∀ prime exponent : ℕ, prime.Prime → Odd prime → 0 < exponent → modulus ≠ prime ^ exponent) :
    ∃ candidate : ℕ, 0 < candidate ∧ candidate < modulus ∧ number.Coprime candidate ∧ threshold number ≤ (orderOf (number : ZMod candidate) : ℝ) := by
  obtain ⟨candidate, prime, exponent, term, hp, odd, pos, value⟩ := original.2 number large
  exact ⟨candidate, term.1.1, lt_of_le_of_ne (term.2 ⟨positive, coprime, reaches⟩)
    (fun eq => excluded prime exponent hp odd pos (eq ▸ value)), term.1.2⟩

theorem reduction_iff : OMA.R_oeis_a394432_R1.H1 ↔ H1 ∧ H2 := by
  refine ⟨?_, fun parts => main parts.1 parts.2⟩
  intro original
  constructor
  · intro number level large odd positive _ top _
    let cut := padicValNat 2 (number + 1) + padicValNat 2 (number - 1) + level
    have order := (binary_cutoff (number := number) (by omega) odd positive).1
    apply earlier_from_original original large (pow_pos (by decide : 0 < 2) cut) ((Nat.coprime_two_right.mpr odd).pow_right cut)
    · change threshold number ≤ (orderOf (number : ZMod (2 ^ cut)) : ℝ)
      rw [order]; exact top
    · intro prime exponent _ oddPrime _ equal
      have even : Even (2 ^ cut) := Nat.even_pow.mpr ⟨by decide, by dsimp [cut]; omega⟩
      exact (oddPrime.pow.not_two_dvd_nat) (equal ▸ even.two_dvd)
  · intro number left right large leftBig rightBig coprime unit _ _ joint _ _
    apply earlier_from_original original large (Nat.mul_pos (by omega) (by omega)) unit
    · rwa [crt_order _ coprime]
    · intro prime exponent hp _ _ value
      have leftDvd : left ∣ prime ^ exponent := value ▸ Nat.dvd_mul_right left right
      have rightDvd : right ∣ prime ^ exponent := value ▸ Nat.dvd_mul_left right left
      obtain ⟨leftLevel, _, leftEq⟩ := (Nat.dvd_prime_pow hp).mp leftDvd
      obtain ⟨rightLevel, _, rightEq⟩ := (Nat.dvd_prime_pow hp).mp rightDvd
      have dividesLeft : prime ∣ left := by
        rw [leftEq]; apply dvd_pow_self; rintro rfl; simp at leftEq; omega
      have dividesRight : prime ∣ right := by
        rw [rightEq]; apply dvd_pow_self; rintro rfl; simp at rightEq; omega
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes coprime dividesLeft dividesRight)

end OMA.R_oeis_a394432_R1_H1_R1
