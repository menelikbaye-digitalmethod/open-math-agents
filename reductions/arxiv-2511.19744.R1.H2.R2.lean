import OMAReductions.R_arxiv_2511_19744_R1

namespace OMA.R_arxiv_2511_19744_R1_H2_R2

open OMA.S_arxiv_2511_19744 OMA.R_arxiv_2511_19744_R1

private theorem absent {number prime : ℕ} (witness : IsTodaPrime number prime) : ¬ prime ∣ number := by
  intro divides
  have product : prime ∣ (4 * number / (prime - 1)) * (prime - 1) := by
    rw [Nat.div_mul_cancel witness.2.2.1]
    exact divides.mul_left 4
  rcases witness.1.dvd_mul.mp product with quotient | predecessor
  · exact (witness.1.coprime_iff_not_dvd.mp witness.2.2.2) quotient
  · have lower := witness.1.two_le
    have upper := Nat.le_of_dvd (show 0 < prime - 1 by omega) predecessor
    omega

private theorem extend {base number prime : ℕ} (divisor : base ∣ number) (witness : IsTodaPrime base prime)
    (missing : ¬ prime ∣ number) : IsTodaPrime number prime :=
  isTodaPrime_of witness.1 witness.2.1
    (witness.2.2.1.trans (Nat.mul_dvd_mul_left 4 divisor)) missing

private theorem survives {base factor : ℕ} (factorPrime : factor.Prime) (exponent : ℕ)
    (pair : ∃ first second, first ≠ second ∧ IsTodaPrime base first ∧ IsTodaPrime base second) :
    ∃ prime, IsTodaPrime base prime ∧ IsTodaPrime (base * factor ^ exponent) prime := by
  obtain ⟨first, second, distinct, firstToda, secondToda⟩ := pair
  have lift {prime : ℕ} (witness : IsTodaPrime base prime) (different : prime ≠ factor) :=
    extend (dvd_mul_right base (factor ^ exponent)) witness fun divides => by
      rcases witness.1.dvd_mul.mp divides with before | power
      · exact absent witness before
      · exact different ((Nat.prime_dvd_prime_iff_eq witness.1 factorPrime).mp
          (witness.1.dvd_of_dvd_pow power))
  by_cases same : first = factor
  · exact ⟨second, secondToda, lift secondToda (fun equal => distinct (same.trans equal.symm))⟩
  · exact ⟨first, firstToda, lift firstToda same⟩

private theorem seedPredecessor {seed multiplier only : ℕ} (positive : 0 < multiplier)
    (witness : IsTodaPrime (seed * multiplier) only)
    (unique : ∀ prime, IsTodaPrime (seed * multiplier) prime → prime = only)
    (smaller : ∀ rest < multiplier, 0 < rest →
      ∃ first second, first ≠ second ∧ IsTodaPrime (seed * rest) first ∧ IsTodaPrime (seed * rest) second) :
    only - 1 ∣ 4 * seed := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd (4 * seed) (only - 1)).mpr
  intro factor power factorPrime required
  obtain ⟨exponent, rest, restFree, decomposition⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd positive.ne' factor factorPrime.ne_one
  have restPos : 0 < rest := Nat.pos_of_ne_zero fun zero => by simp [decomposition, zero] at positive
  have predecessor : only - 1 ∣ 4 * (seed * rest) := by
    by_cases zero : exponent = 0
    · have same : multiplier = rest := by simpa [zero] using decomposition
      simpa [same] using witness.2.2.1
    · have less : rest < multiplier := calc
        rest = 1 * rest := (one_mul _).symm
        _ < factor ^ exponent * rest := Nat.mul_lt_mul_of_pos_right (one_lt_pow' factorPrime.one_lt zero) restPos
        _ = multiplier := decomposition.symm
      obtain ⟨prime, before, after⟩ := survives factorPrime exponent (smaller rest less restPos)
      have now : IsTodaPrime (seed * multiplier) prime := by
        simpa [decomposition, mul_assoc, mul_left_comm, mul_comm] using after
      rw [← unique prime now]
      exact before.2.2.1
  have before : factor ^ power ∣ (4 * seed) * rest := by simpa [mul_assoc] using required.trans predecessor
  exact (Nat.Coprime.pow_left _ (factorPrime.coprime_iff_not_dvd.mpr restFree)).dvd_of_dvd_mul_right before

private theorem primeByTrial {candidate : ℕ} (lower : 2 ≤ candidate) (upper : candidate < 408 * 408)
    (trial : ∀ divisor : Fin 408, 2 ≤ divisor.val → divisor.val * divisor.val ≤ candidate → ¬ divisor.val ∣ candidate) :
    candidate.Prime := by
  by_contra composite
  have square : candidate.minFac * candidate.minFac ≤ candidate := by
    simpa [pow_two] using Nat.minFac_sq_le_self (show 0 < candidate by omega) composite
  have within : candidate.minFac < 408 := by
    by_contra! large
    have tooBig := Nat.mul_le_mul large large
    omega
  exact trial ⟨candidate.minFac, within⟩ (Nat.minFac_prime (by omega : candidate ≠ 1)).two_le square (Nat.minFac_dvd candidate)

private theorem forcedProduct {number seed only : ℕ} (chain : List ℕ) (allowed : ℕ → Prop)
    (unique : ∀ prime, IsTodaPrime number prime → prime = only) (start : seed ∣ number)
    (different : ∀ prime, allowed prime → prime ≠ only)
    (valid : ∀ index : Fin chain.length,
      let prime := chain.get index
      let previousProduct := seed * (chain.take index.val).prod
      2 ≤ prime ∧ prime < 408 * 408 ∧
        (∀ divisor : Fin 408, 2 ≤ divisor.val → divisor.val * divisor.val ≤ prime → ¬ divisor.val ∣ prime) ∧
        Odd prime ∧ (prime - 1) ∣ 4 * previousProduct ∧
        previousProduct.Coprime prime ∧ allowed prime) :
    seed * chain.prod ∣ number := by
  have grow : ∀ count : ℕ, count ≤ chain.length → seed * (chain.take count).prod ∣ number := by
    intro count
    induction count with
    | zero => simpa using start
    | succ index prior =>
      intro within
      have inside : index < chain.length := by omega
      have previous := prior inside.le
      obtain ⟨lower, upper, trial, odd, predecessor, independent, permitted⟩ := valid ⟨index, inside⟩
      have divides : chain[index] ∣ number := by
        by_contra missing
        exact different _ permitted (unique _ (isTodaPrime_of (primeByTrial lower upper trial) odd
          (predecessor.trans (Nat.mul_dvd_mul_left 4 previous)) missing))
      rw [List.take_succ_eq_append_getElem inside, List.prod_append]
      simpa [mul_assoc] using independent.mul_dvd_of_dvd_of_dvd previous divides
  simpa using grow chain.length le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sizeOfFailure {number only : ℕ} (positive : 0 < number)
    (unique : ∀ prime, IsTodaPrime number prime → prime = only) (predecessor : only - 1 ∣ 1092) :
    10 ^ 100 < number := by
  by_cases isFive : only = 5
  · let chain : List ℕ := [3,7,13,29,43,53,59,79,107,157,173,317,347,349,547,643,709,743,827,1039,
      1093,1487,1499,2083,2213,2237,2423,2437,2837,2999,3319,3613,4157,4373,4397,4583,4603]
    have product := forcedProduct chain (fun prime => prime ≠ 5) unique (one_dvd number)
      (fun prime permitted equal => permitted (equal.trans isFive)) (by dsimp only [chain]; decide +kernel)
    exact lt_of_lt_of_le (show 10 ^ 100 < 1 * chain.prod by dsimp only [chain]; decide)
      (Nat.le_of_dvd positive product)
  · have next : 5 ∣ number := by
      by_contra missing
      exact isFive (unique 5 (toda5 missing)).symm
    let chain : List ℕ := [11,23,47,461,941,1013,2027,2069,2531,4139,5171,9221,10343,18443,20261,
      36887,41381,82763,82781,86573,89189,103421,103511,106031,111431,165527]
    have product := forcedProduct chain (fun prime => ¬ (prime - 1) ∣ 1092) unique next
      (fun prime permitted equal => permitted (by simpa [equal] using predecessor)) (by dsimp only [chain]; decide +kernel)
    exact lt_of_lt_of_le (show 10 ^ 100 < 5 * chain.prod by dsimp only [chain]; decide)
      (Nat.le_of_dvd positive product)

private theorem firstFailure {seed mult : ℕ} (seedPos : 0 < seed) (seedScale : 4 * seed ∣ 1092)
    (basePair : ∃ first second, first ≠ second ∧ IsTodaPrime seed first ∧ IsTodaPrime seed second)
    (multPos : 0 < mult)
    (smaller : ∀ rest < mult, 0 < rest → ∃ first second, first ≠ second ∧
      IsTodaPrime (seed * rest) first ∧ IsTodaPrime (seed * rest) second)
    (failure : ¬ ∃ first second, first ≠ second ∧ IsTodaPrime (seed * mult) first ∧ IsTodaPrime (seed * mult) second) :
    ∃ only, IsTodaPrime (seed * mult) only ∧ IsTodaPrime seed only ∧
      (∀ prime, IsTodaPrime (seed * mult) prime → prime = only) ∧ 10 ^ 100 < seed * mult := by
  have nonunit : mult ≠ 1 := fun unit => failure (by simpa [unit] using basePair)
  have factorPrime := Nat.minFac_prime nonunit
  obtain ⟨rest, decomposition⟩ := Nat.minFac_dvd mult
  have restPos : 0 < rest := Nat.pos_of_ne_zero fun zero => by
    have zeroMult : mult = 0 := by simpa [zero] using decomposition
    omega
  have less : rest < mult := calc
    rest = 1 * rest := (one_mul _).symm
    _ < mult.minFac * rest := Nat.mul_lt_mul_of_pos_right factorPrime.one_lt restPos
    _ = mult := decomposition.symm
  obtain ⟨only, _, after⟩ := survives factorPrime 1 (smaller rest less restPos)
  have atNumber : IsTodaPrime (seed * mult) only := by
    rw [decomposition]
    simpa [mul_assoc, mul_comm, mul_left_comm] using after
  have unique : ∀ prime, IsTodaPrime (seed * mult) prime → prime = only := by
    intro prime found
    by_contra different
    exact failure ⟨prime, only, different, found, atNumber⟩
  have seedDiv := dvd_mul_right seed mult
  have predecessor := seedPredecessor multPos atNumber unique smaller
  have atSeed : IsTodaPrime seed only := isTodaPrime_of atNumber.1 atNumber.2.1 predecessor
    (fun divisor => absent atNumber (divisor.trans seedDiv))
  exact ⟨only, atNumber, atSeed, unique, sizeOfFailure (Nat.mul_pos seedPos multPos) unique (predecessor.trans seedScale)⟩

theorem twoTodaPrimesThroughGoogol {number : ℕ} (positive : 0 < number)
    (bounded : number ≤ 10 ^ 100) : ∃ first second, first ≠ second ∧ IsTodaPrime number first ∧ IsTodaPrime number second := by
  have basePair : ∃ first second, first ≠ second ∧ IsTodaPrime 1 first ∧ IsTodaPrime 1 second :=
    ⟨3, 5, by decide, toda3 (by decide), toda5 (by decide)⟩
  suffices all : ∀ mult : ℕ, 0 < mult → mult ≤ 10 ^ 100 → ∃ first second, first ≠ second ∧
      IsTodaPrime (1 * mult) first ∧ IsTodaPrime (1 * mult) second by simpa using all number positive bounded
  intro mult
  induction mult using Nat.strong_induction_on with
  | h mult smaller =>
    intro multPos limit
    by_contra failure
    obtain ⟨_, _, _, _, huge⟩ := firstFailure (seed := 1) (by decide) (by decide) basePair multPos
      (fun rest less pos => smaller rest less pos (by omega)) failure
    rw [one_mul] at huge
    omega

def H1 : Prop :=
  ∀ number : ℕ, 10 ^ 100 < number → 273 ∣ number → ¬ 5 ∣ number →
    (∀ prime : ℕ, IsTodaPrime (Nat.gcd (273 * 5 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) number) prime →
      prime ≠ 5 → prime ∣ number) → ∃ extra : ℕ, extra ≠ 5 ∧ IsTodaPrime number extra

def H2 : Prop :=
  ∀ number missing : ℕ, 10 ^ 100 < number → 273 ∣ number → 5 ∣ number →
    IsTodaPrime 273 missing → ¬ missing ∣ number →
    (∀ prime : ℕ, IsTodaPrime (Nat.gcd (273 * 5 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) number) prime →
      prime ≠ missing → prime ∣ number) → ∃ extra : ℕ, extra ≠ missing ∧ IsTodaPrime number extra

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1.H2 := by
  intro missingFive otherMissing number positive divides
  obtain ⟨multiplier, rfl⟩ := divides
  suffices all : ∀ mult : ℕ, 0 < mult → ∃ first second, first ≠ second ∧
      IsTodaPrime (273 * mult) first ∧ IsTodaPrime (273 * mult) second from all multiplier (by omega)
  intro mult
  induction mult using Nat.strong_induction_on with
  | h mult smaller =>
    intro multPos
    by_contra failure
    have basePair : ∃ first second, first ≠ second ∧ IsTodaPrime 273 first ∧ IsTodaPrime 273 second :=
      ⟨5, 29, by decide, toda5 (by decide), isTodaPrime_of (by decide) (by decide) (by decide) (by decide)⟩
    obtain ⟨only, atNumber, atSeed, unique, huge⟩ := firstFailure (seed := 273) (by decide) (by decide) basePair multPos smaller failure
    have seedDiv := dvd_mul_right 273 mult
    have blocked {base : ℕ} (divisor : base ∣ 273 * mult) :
        ∀ prime, IsTodaPrime base prime → prime ≠ only → prime ∣ 273 * mult := by
      intro prime found different
      by_contra missing
      exact different (unique prime (extend divisor found missing))
    by_cases isFive : only = 5
    · subst only
      obtain ⟨extra, different, found⟩ := missingFive _ huge seedDiv (absent atNumber) (blocked (Nat.gcd_dvd_right _ _))
      exact different (unique extra found)
    · have five : IsTodaPrime 273 5 := toda5 (by decide)
      obtain ⟨extra, different, found⟩ := otherMissing _ only huge seedDiv (blocked seedDiv 5 five (Ne.symm isFive))
        atSeed (absent atNumber) (blocked (Nat.gcd_dvd_right _ _))
      exact different (unique extra found)

end OMA.R_arxiv_2511_19744_R1_H2_R2
