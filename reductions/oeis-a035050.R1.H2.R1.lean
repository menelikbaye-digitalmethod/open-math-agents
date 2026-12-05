import OMAReductions.R_oeis_a035050_R1
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.R_oeis_a035050_R1_H2_R1

def H1 : Prop :=
  ∀ level least : ℕ, 20909 ≤ level → 1 ≤ least → least < 2 ^ level → Odd least →
    (least * 2 ^ level + 1).Prime →
    (∀ smaller : ℕ, 1 ≤ smaller → smaller < least → ¬ (smaller * 2 ^ level + 1).Prime) →
    3 ∣ 2 * least * 2 ^ level + 1 → ¬ (4 * least * 2 ^ level + 1).Prime →
    ∃ replacement : ℕ, least < replacement ∧ Even replacement ∧ replacement < 4 * 2 ^ level ∧
      (replacement * 2 ^ level + 1).Prime

def H2 : Prop :=
  ∀ level least : ℕ, 20909 ≤ level → 1 ≤ least → least < 2 ^ level → Odd least →
    (least * 2 ^ level + 1).Prime →
    (∀ smaller : ℕ, 1 ≤ smaller → smaller < least → ¬ (smaller * 2 ^ level + 1).Prime) →
    ¬ 3 ∣ 2 * least * 2 ^ level + 1 → ¬ (2 * least * 2 ^ level + 1).Prime →
    ¬ (4 * least * 2 ^ level + 1).Prime →
    ∃ replacement : ℕ, least < replacement ∧ Even replacement ∧ replacement < 4 * 2 ^ level ∧
      (replacement * 2 ^ level + 1).Prime

theorem iteratedSquares (modulus seed steps : ℕ) :
    ((((fun value : ℕ => value ^ 2 % modulus)^[steps] seed : ℕ)) : ZMod modulus) =
      (seed : ZMod modulus) ^ (2 ^ steps) := by
  induction steps with
  | zero => simp
  | succ prev ih =>
    rw [Function.iterate_succ_apply', ZMod.natCast_mod, Nat.cast_pow, ih, pow_succ (2 : ℕ), pow_mul]

theorem prothCertificate {scale steps seed : ℕ} (positive : 0 < scale) (small : scale < 2 ^ (steps + 1))
    (residue : let modulus := scale * 2 ^ (steps + 1) + 1
      ((fun value : ℕ => value ^ 2 % modulus)^[steps] seed) % modulus = modulus - 1) :
    (scale * 2 ^ (steps + 1) + 1).Prime := by
  let size : ℕ := 2 ^ (steps + 1)
  let number := scale * size + 1
  let least := number.minFac
  have sizePos : 0 < size := pow_pos (by decide) _
  have productPos := Nat.mul_pos positive sizePos
  have numberLarge : 1 < number := by dsimp [number]; omega
  have leastPrime : least.Prime := Nat.minFac_prime (by omega : number ≠ 1)
  have divides : least ∣ number := Nat.minFac_dvd number
  let : Fact least.Prime := ⟨leastPrime⟩
  have oddShape : number = 2 * (scale * 2 ^ steps) + 1 := by dsimp [number, size]; rw [pow_succ]; ring
  have leastNotTwo : least ≠ 2 := by
    intro equal
    rw [equal, oddShape] at divides
    omega
  have leastLower := leastPrime.two_le
  let : Fact (2 < least) := ⟨by omega⟩
  change ((fun value : ℕ => value ^ 2 % number)^[steps] seed) % number = number - 1 at residue
  have signature : (seed : ZMod number) ^ (2 ^ steps) = -1 := by
    rw [← iteratedSquares number seed steps, ← ZMod.natCast_mod _ number, residue,
      Nat.cast_sub (by omega : 1 ≤ number), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have primeSignature : (seed : ZMod least) ^ (2 ^ steps) = -1 := by
    simpa only [map_pow, map_natCast, map_neg, map_one] using congrArg (ZMod.castHom divides (ZMod least)) signature
  have nonzero : (seed : ZMod least) ≠ 0 := by
    intro equal
    rw [equal, zero_pow (by positivity : 2 ^ steps ≠ 0)] at primeSignature
    exact (neg_ne_zero.mpr one_ne_zero) primeSignature.symm
  have order : orderOf (seed : ZMod least) = size := by
    apply orderOf_eq_prime_pow (p := 2) (n := steps)
    · rw [primeSignature]; exact ZMod.neg_one_ne_one
    · rw [pow_succ (2 : ℕ), pow_mul, primeSignature]; norm_num
  have divisor := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nonzero)
  rw [order] at divisor
  have sizeLe := Nat.le_of_dvd (by omega : 0 < least - 1) divisor
  have large : size + 1 ≤ least := by omega
  have upper : number < (size + 1) ^ 2 := by
    have compare := Nat.mul_le_mul_right size (show scale ≤ size from small.le)
    dsimp [number]
    nlinarith only [compare, sizePos]
  by_contra composite
  have lower := Nat.minFac_sq_le_self (show 0 < number by omega) composite
  change least ^ 2 ≤ number at lower
  exact (not_lt_of_ge lower) (upper.trans_le (Nat.pow_le_pow_left large 2))

theorem primeInterval {scale height first last : ℕ} (scalePositive : 0 < scale)
    (initial : scale * 2 ^ (height - first) < 2 ^ first) (lower : first ≤ last)
    (upper : last ≤ height) (prime : (scale * 2 ^ height + 1).Prime) :
    ∃ multiplier : ℕ, 1 ≤ multiplier ∧ multiplier < 2 ^ last ∧ (multiplier * 2 ^ last + 1).Prime := by
  refine ⟨scale * 2 ^ (height - last), Nat.mul_pos scalePositive (pow_pos (by decide) _), ?_, ?_⟩
  · have smaller := Nat.pow_le_pow_right (by decide : 0 < 2) (show height - last ≤ height - first by omega)
    exact ((Nat.mul_le_mul_left scale smaller).trans_lt initial).trans_le (Nat.pow_le_pow_right (by decide) lower)
  · rwa [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel upper]

set_option maxRecDepth 80000 in
theorem anchor46 : (19 * 2 ^ 46 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 45) (seed := 3 ^ 19) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
theorem anchor88 : (61 * 2 ^ 88 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 87) (seed := 3 ^ 61) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
theorem anchor169 : (183 * 2 ^ 169 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 168) (seed := 5 ^ 183) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
theorem anchor333 : (45 * 2 ^ 333 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 332) (seed := 13 ^ 45) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
theorem anchor661 : (36 * 2 ^ 661 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 660) (seed := 5 ^ 36) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
theorem anchor1315 : (239 * 2 ^ 1315 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 1314) (seed := 3 ^ 239) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
theorem anchor2620 : (1296 * 2 ^ 2620 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 2619) (seed := 5 ^ 1296) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
theorem anchor5233 : (264 * 2 ^ 5233 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 5232) (seed := 19 ^ 264) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
theorem anchor10455 : (2340 * 2 ^ 10455 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 10454) (seed := 7 ^ 2340) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
theorem anchor20909 : (3 * 2 ^ 20909 + 1 : ℕ).Prime := by
  exact prothCertificate (steps := 20908) (seed := 5 ^ 3) (by decide) (by decide +kernel) (by decide +kernel)

theorem checkedWindow (level : ℕ) (start : 31 ≤ level) (finish : level ≤ 20909) :
    ∃ multiplier : ℕ, 1 ≤ multiplier ∧ multiplier < 2 ^ level ∧ (multiplier * 2 ^ level + 1).Prime := by
  by_cases below46 : level ≤ 46
  · exact primeInterval (first := 31) (by decide) (by decide +kernel) (by omega) below46 anchor46
  by_cases below88 : level ≤ 88
  · exact primeInterval (first := 47) (by decide) (by decide +kernel) (by omega) below88 anchor88
  by_cases below169 : level ≤ 169
  · exact primeInterval (first := 89) (by decide) (by decide +kernel) (by omega) below169 anchor169
  by_cases below333 : level ≤ 333
  · exact primeInterval (first := 170) (by decide) (by decide +kernel) (by omega) below333 anchor333
  by_cases below661 : level ≤ 661
  · exact primeInterval (first := 334) (by decide) (by decide +kernel) (by omega) below661 anchor661
  by_cases below1315 : level ≤ 1315
  · exact primeInterval (first := 662) (by decide) (by decide +kernel) (by omega) below1315 anchor1315
  by_cases below2620 : level ≤ 2620
  · exact primeInterval (first := 1316) (by decide) (by decide +kernel) (by omega) below2620 anchor2620
  by_cases below5233 : level ≤ 5233
  · exact primeInterval (first := 2621) (by decide) (by decide +kernel) (by omega) below5233 anchor5233
  by_cases below10455 : level ≤ 10455
  · exact primeInterval (first := 5234) (by decide) (by decide +kernel) (by omega) below10455 anchor10455
  exact primeInterval (first := 10456) (by decide) (by decide +kernel) (by omega) finish anchor20909

theorem halveEven {level candidate : ℕ} (positive : 1 ≤ candidate) (even : Even candidate)
    (small : candidate < 4 * 2 ^ level) (prime : (candidate * 2 ^ level + 1).Prime) :
    ∃ half : ℕ, 1 ≤ half ∧ half < 2 ^ (level + 1) ∧ (half * 2 ^ (level + 1) + 1).Prime := by
  obtain ⟨half, equal⟩ := even
  have identity : candidate * 2 ^ level + 1 = half * 2 ^ (level + 1) + 1 := by rw [equal, pow_succ]; ring
  refine ⟨half, by omega, ?_, identity ▸ prime⟩
  rw [pow_succ]
  omega

theorem carryStep (factorThree : H1) (otherFactors : H2) {level : ℕ} (large : 20909 ≤ level)
    (available : ∃ multiplier : ℕ, 1 ≤ multiplier ∧ multiplier < 2 ^ level ∧ (multiplier * 2 ^ level + 1).Prime) :
    ∃ multiplier : ℕ, 1 ≤ multiplier ∧ multiplier < 2 ^ (level + 1) ∧
      (multiplier * 2 ^ (level + 1) + 1).Prime := by
  classical
  let least := Nat.find available
  obtain ⟨positive, small, prime⟩ := (show 1 ≤ least ∧ least < 2 ^ level ∧ (least * 2 ^ level + 1).Prime from Nat.find_spec available)
  have minimal (smaller : ℕ) (pos : 1 ≤ smaller) (less : smaller < least) : ¬ (smaller * 2 ^ level + 1).Prime := by
    intro isPrime
    exact Nat.find_min available less ⟨pos, less.trans small, isPrime⟩
  by_cases even : Even least
  · exact halveEven positive even (by omega) prime
  have odd := Nat.not_even_iff_odd.mp even
  by_cases twice : (2 * least * 2 ^ level + 1).Prime
  · exact halveEven (by omega) ⟨least, by omega⟩ (by omega) twice
  by_cases four : (4 * least * 2 ^ level + 1).Prime
  · exact halveEven (by omega) ⟨2 * least, by omega⟩ (by omega) four
  by_cases three : 3 ∣ 2 * least * 2 ^ level + 1
  · obtain ⟨next, greater, evenNext, nextBound, nextPrime⟩ :=
      factorThree level least large positive small odd prime minimal three four
    exact halveEven (by omega) evenNext nextBound nextPrime
  · obtain ⟨next, greater, evenNext, nextBound, nextPrime⟩ :=
      otherFactors level least large positive small odd prime minimal three twice four
    exact halveEven (by omega) evenNext nextBound nextPrime

theorem necessaryReplacement (whole : OMA.R_oeis_a035050_R1.H2) {level least : ℕ}
    (large : 20909 ≤ level) (odd : Odd least)
    (minimal : ∀ smaller : ℕ, 1 ≤ smaller → smaller < least → ¬ (smaller * 2 ^ level + 1).Prime) :
    ∃ replacement : ℕ, least < replacement ∧ Even replacement ∧ replacement < 4 * 2 ^ level ∧
      (replacement * 2 ^ level + 1).Prime := by
  obtain ⟨half, positive, small, prime⟩ := whole (level + 1) (by omega) (by omega)
  have identity : 2 * half * 2 ^ level + 1 = half * 2 ^ (level + 1) + 1 := by rw [pow_succ]; ring
  have liftPrime : (2 * half * 2 ^ level + 1).Prime := identity.symm ▸ prime
  have distinct : 2 * half ≠ least := by obtain ⟨value, equal⟩ := odd; omega
  have above : least < 2 * half := by
    by_contra! smaller
    exact minimal _ (by omega) (by omega) liftPrime
  rw [pow_succ] at small
  exact ⟨2 * half, above, ⟨half, by omega⟩, by omega, liftPrime⟩

theorem necessary (whole : OMA.R_oeis_a035050_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro level least large _ _ odd _ minimal _ _
    exact necessaryReplacement whole large odd minimal
  · intro level least large _ _ odd _ minimal _ _ _
    exact necessaryReplacement whole large odd minimal

theorem main : H1 → H2 → OMA.R_oeis_a035050_R1.H2 := by
  intro factorThree otherFactors level positiveLevel aboveThirty
  by_cases inWindow : level ≤ 20909
  · exact checkedWindow _ (by omega) inWindow
  have lower : 20909 ≤ level := by omega
  clear inWindow aboveThirty positiveLevel
  induction level, lower using Nat.le_induction with
  | base => exact checkedWindow 20909 (by decide) le_rfl
  | succ level large ih => exact carryStep factorThree otherFactors large ih

end OMA.R_oeis_a035050_R1_H2_R1
