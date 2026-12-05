import OMAReductions.R_oeis_a074777_R1_H1_R1

/-! Removing repeated copies of an odd prime gives an exact positive correction to the totient divisor sum.
An equality at the original integer therefore requires an exact, divisible deficit at a smaller integer. -/

open ArithmeticFunction

namespace OMA.R_oeis_a074777_R1_H1_R1_H2_R1

def H1 : Prop := ∀ prime core depth tail : ℕ, prime.Prime → prime ≠ 2 → 0 < core → prime ∣ core → ¬ prime ^ 2 ∣ core →
  core.totient = prime ^ depth * tail → prime.Coprime tail → 2 * sigma 1 core.totient < core → prime ∣ sigma 1 tail →
  core - 2 * sigma 1 core.totient ≠ 2 * (sigma 1 tail / prime)

def H2 : Prop := ∀ prime core depth tail steps : ℕ, prime.Prime → prime ≠ 2 → 2 ≤ steps → 0 < core →
  prime ∣ core → ¬ prime ^ 2 ∣ core → core.totient = prime ^ depth * tail → prime.Coprime tail →
  2 * sigma 1 core.totient < core → prime ^ steps ∣ sigma 1 tail →
  core - 2 * sigma 1 core.totient ≠ (2 * ∑ idx ∈ Finset.range steps, prime ^ idx) * (sigma 1 tail / prime ^ steps)

theorem geometricNext (prime terms : ℕ) :
    ∑ idx ∈ Finset.range (terms + 1), prime ^ idx = 1 + prime * ∑ idx ∈ Finset.range terms, prime ^ idx := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ', Nat.add_comm]

theorem increment {prime depth tail : ℕ} (primeOk : prime.Prime) (coprime : prime.Coprime tail) :
    sigma 1 (prime * (prime ^ depth * tail)) = prime * sigma 1 (prime ^ depth * tail) + sigma 1 tail := by
  rw [← Nat.mul_assoc, ← pow_succ', isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_left (depth + 1)),
    isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_left depth), sigma_one_apply_prime_pow primeOk,
    sigma_one_apply_prime_pow primeOk, geometricNext prime (depth + 1)]
  ring

theorem iteratedPhi {prime core : ℕ} (primeOk : prime.Prime) (divides : prime ∣ core) (steps : ℕ) :
    Nat.totient (prime ^ steps * core) = prime ^ steps * Nat.totient core := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [pow_succ', Nat.mul_assoc, Nat.totient_mul_of_prime_of_dvd primeOk (divides.trans (dvd_mul_left core (prime ^ steps))), ih, Nat.mul_assoc]

theorem iteratedSigma {prime depth tail : ℕ} (primeOk : prime.Prime) (coprime : prime.Coprime tail) (steps : ℕ) :
    sigma 1 (prime ^ steps * (prime ^ depth * tail)) = prime ^ steps * sigma 1 (prime ^ depth * tail) +
      (∑ idx ∈ Finset.range steps, prime ^ idx) * sigma 1 tail := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    have same : prime ^ steps * (prime ^ depth * tail) = prime ^ (steps + depth) * tail := by rw [pow_add, Nat.mul_assoc]
    rw [pow_succ', Nat.mul_assoc, same, increment primeOk coprime, ← same, ih, geometricNext prime steps]
    ring

theorem chargeCoprime {prime steps : ℕ} (primeOk : prime.Prime) (oddPrime : prime ≠ 2) (nonzero : 0 < steps) :
    (prime ^ steps).Coprime (2 * ∑ idx ∈ Finset.range steps, prime ^ idx) := by
  have baseTwo : prime.Coprime 2 := primeOk.coprime_iff_not_dvd.mpr (fun divides =>
    oddPrime (((Nat.dvd_prime Nat.prime_two).mp divides).resolve_left primeOk.ne_one))
  have noGeom : ¬ prime ∣ ∑ idx ∈ Finset.range steps, prime ^ idx := by
    obtain ⟨prev, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero.ne'
    rw [geometricNext]
    intro both
    have one := (Nat.dvd_add_iff_left (m := 1) (dvd_mul_right prime _)).mpr both
    exact primeOk.not_dvd_one one
  exact (baseTwo.mul_right (primeOk.coprime_iff_not_dvd.mpr noGeom)).pow_left steps

theorem valuationDebt {prime core depth tail steps : ℕ} (primeOk : prime.Prime) (oddPrime : prime ≠ 2)
    (divides : prime ∣ core) (positive : 0 < core) (nonzero : 0 < steps) (coprime : prime.Coprime tail)
    (phiSplit : core.totient = prime ^ depth * tail)
    (equality : 2 * sigma 1 ((prime ^ steps * core).totient) = prime ^ steps * core) :
    2 * sigma 1 core.totient < core ∧ prime ^ steps ∣ sigma 1 tail ∧
    core - 2 * sigma 1 core.totient = (2 * ∑ idx ∈ Finset.range steps, prime ^ idx) * (sigma 1 tail / prime ^ steps) := by
  let scale := prime ^ steps
  let geom := ∑ idx ∈ Finset.range steps, prime ^ idx
  let score := 2 * sigma 1 core.totient
  have multiple := iteratedPhi primeOk divides steps
  have sum := iteratedSigma (depth := depth) primeOk coprime steps
  rw [← phiSplit] at sum
  rw [multiple, sum] at equality
  have balanced : scale * score + (2 * geom) * sigma 1 tail = scale * core := by
    calc
      _ = 2 * (scale * sigma 1 core.totient + geom * sigma 1 tail) := by dsimp [score]; ring
      _ = _ := equality
  have geomPos : 0 < geom := by
    have box := Finset.single_le_sum (f := fun idx : ℕ => prime ^ idx) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr nonzero)
    have one : 1 ≤ geom := by simpa [geom] using box
    exact Nat.zero_lt_one.trans_le one
  have positivePhi : 0 < core.totient := Nat.totient_pos.mpr positive
  have tailPos : 0 < tail := by by_contra! small; rw [phiSplit, show tail = 0 by omega, Nat.mul_zero] at positivePhi; omega
  have chargePos := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) geomPos) (sigma_pos 1 tail tailPos.ne')
  have scalePos : 0 < scale := pow_pos primeOk.pos _
  have less : score < core := (Nat.mul_lt_mul_left scalePos).mp (by omega)
  have dsum : scale ∣ scale * score + (2 * geom) * sigma 1 tail := balanced.symm ▸ dvd_mul_right scale core
  have charge := (Nat.dvd_add_iff_right (dvd_mul_right scale score)).mpr dsum
  have band := chargeCoprime primeOk oddPrime nonzero
  have exactDiv : scale ∣ sigma 1 tail := band.dvd_of_dvd_mul_left charge
  have product : scale * (sigma 1 tail / scale) = sigma 1 tail := Nat.mul_div_cancel' exactDiv
  have cancel : score + 2 * geom * (sigma 1 tail / scale) = core := by
    apply Nat.eq_of_mul_eq_mul_left scalePos
    calc
      scale * (score + 2 * geom * (sigma 1 tail / scale)) = scale * score + 2 * geom * (scale * (sigma 1 tail / scale)) := by ring
      _ = scale * core := by rw [product, balanced]
  exact ⟨less, exactDiv, by change core - score = 2 * geom * (sigma 1 tail / scale); omega⟩

theorem repeatedPrimeDescent {value prime : ℕ} (positive : 0 < value) (primeOk : prime.Prime) (oddPrime : prime ≠ 2)
    (repeated : prime ^ 2 ∣ value) (equality : 2 * sigma 1 value.totient = value) :
    ∃ steps core depth tail : ℕ, 0 < steps ∧ core < value ∧ value = prime ^ steps * core ∧ prime ∣ core ∧
      ¬ prime ^ 2 ∣ core ∧ core.totient = prime ^ depth * tail ∧ prime.Coprime tail ∧
      2 * sigma 1 core.totient < core ∧ prime ^ steps ∣ sigma 1 tail ∧
      core - 2 * sigma 1 core.totient = (2 * ∑ idx ∈ Finset.range steps, prime ^ idx) * (sigma 1 tail / prime ^ steps) := by
  obtain ⟨power, base, noPrime, split⟩ := Nat.exists_eq_pow_mul_and_not_dvd positive.ne' prime primeOk.ne_one
  have twice : 2 ≤ power := by
    by_contra! small
    have div := repeated
    rw [split] at div
    interval_cases power
    · simp at div
      exact noPrime ((dvd_pow_self prime (by decide : 2 ≠ 0)).trans div)
    · rw [pow_one, pow_two] at div
      exact noPrime (Nat.dvd_of_mul_dvd_mul_left primeOk.pos div)
  let steps := power - 1
  let core := prime * base
  have stepsPos : 0 < steps := by dsimp [steps]; omega
  have shape : value = prime ^ steps * core := by rw [split, show power = steps + 1 by dsimp [steps]; omega, pow_succ, Nat.mul_assoc]
  have basePos : 0 < base := by by_contra! small; rw [split, show base = 0 by omega, Nat.mul_zero] at positive; omega
  have corePos : 0 < core := Nat.mul_pos primeOk.pos basePos
  have divCore : prime ∣ core := dvd_mul_right _ _
  have oneCopy : ¬ prime ^ 2 ∣ core := by rw [pow_two]; exact fun div => noPrime (Nat.dvd_of_mul_dvd_mul_left primeOk.pos div)
  obtain ⟨depth, tail, notTail, phiSplit⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.totient_pos.mpr corePos).ne' prime primeOk.ne_one
  have cop := primeOk.coprime_iff_not_dvd.mpr notTail
  have growth : 1 < prime ^ steps := Nat.one_lt_pow stepsPos.ne' primeOk.one_lt
  have lower : core < value := by rw [shape]; simpa using (Nat.mul_lt_mul_right corePos).mpr growth
  exact ⟨steps, core, depth, tail, stepsPos, lower, shape, divCore, oneCopy, phiSplit, cop,
    valuationDebt primeOk oddPrime divCore corePos stepsPos cop phiSplit (shape ▸ equality)⟩

theorem globalSuffices (bound : ∀ value : ℕ, 0 < value → value ≤ 2 * sigma 1 value.totient) :
    ∀ value : ℕ, 0 < value → 2 * sigma 1 value.totient = value →
    ∀ prime ∈ value.primeFactors, prime ≠ 2 → ¬ prime ^ 2 ∣ value := by
  intro value pos equality prime mem oddPrime repeated
  obtain ⟨steps, core, depth, tail, _, _, shape, _, _, _, _, small, _, _⟩ :=
    repeatedPrimeDescent pos (Nat.mem_primeFactors.mp mem).1 oddPrime repeated equality
  have corePos : 0 < core := by by_contra! zero; rw [shape, show core = 0 by omega, Nat.mul_zero] at pos; omega
  exact (not_lt_of_ge (bound core corePos)) small

theorem chargeEquation {prime core depth tail steps : ℕ} (primeOk : prime.Prime) (divCore : prime ∣ core)
    (cop : prime.Coprime tail) (shape : core.totient = prime ^ depth * tail) :
    2 * sigma 1 ((prime ^ steps * core).totient) = prime ^ steps * (2 * sigma 1 core.totient) +
      (2 * ∑ idx ∈ Finset.range steps, prime ^ idx) * sigma 1 tail := by
  rw [iteratedPhi primeOk divCore steps, shape, iteratedSigma primeOk cop]
  ring

theorem rebuild {prime core depth tail steps : ℕ} (primeOk : prime.Prime) (divCore : prime ∣ core)
    (cop : prime.Coprime tail) (shape : core.totient = prime ^ depth * tail)
    (lower : 2 * sigma 1 core.totient < core) (band : prime ^ steps ∣ sigma 1 tail)
    (debt : core - 2 * sigma 1 core.totient = (2 * ∑ idx ∈ Finset.range steps, prime ^ idx) * (sigma 1 tail / prime ^ steps)) :
    2 * sigma 1 ((prime ^ steps * core).totient) = prime ^ steps * core := by
  let scale := prime ^ steps
  let charge := 2 * ∑ idx ∈ Finset.range steps, prime ^ idx
  let score := 2 * sigma 1 core.totient
  have amt : core - score = charge * (sigma 1 tail / scale) := debt
  have whole : score + charge * (sigma 1 tail / scale) = core := by change score < core at lower; omega
  have product : scale * (sigma 1 tail / scale) = sigma 1 tail := Nat.mul_div_cancel' band
  rw [chargeEquation primeOk divCore cop shape]
  calc
    scale * score + charge * sigma 1 tail = scale * score + charge * (scale * (sigma 1 tail / scale)) := by rw [product]
    _ = scale * (score + charge * (sigma 1 tail / scale)) := by ring
    _ = _ := by rw [whole]

theorem main : H1 → H2 → OMA.R_oeis_a074777_R1_H1_R1.H2 := by
  intro single deep value positive equality prime mem oddPrime repeated
  have primeOk := (Nat.mem_primeFactors.mp mem).1
  obtain ⟨steps, core, depth, tail, stepsPos, _, shape, divCore, oneCopy, shapePhi, cop, short, band, debt⟩ :=
    repeatedPrimeDescent positive primeOk oddPrime repeated equality
  have corePos : 0 < core := by by_contra! zero; rw [shape, show core = 0 by omega, Nat.mul_zero] at positive; omega
  by_cases one : steps = 1
  · subst steps
    exact single prime core depth tail primeOk oddPrime corePos divCore oneCopy shapePhi cop short (by simpa using band) (by simpa using debt)
  · exact deep prime core depth tail steps primeOk oddPrime (by omega) corePos divCore oneCopy shapePhi cop short band debt

theorem necessary : OMA.R_oeis_a074777_R1_H1_R1.H2 → H1 ∧ H2 := by
  intro excludes
  have missing (prime core depth tail steps : ℕ) (primeOk : prime.Prime) (oddPrime : prime ≠ 2) (nonzero : 0 < steps)
      (positive : 0 < core) (divCore : prime ∣ core) (shape : core.totient = prime ^ depth * tail) (cop : prime.Coprime tail)
      (short : 2 * sigma 1 core.totient < core) (band : prime ^ steps ∣ sigma 1 tail) :
      core - 2 * sigma 1 core.totient ≠ (2 * ∑ idx ∈ Finset.range steps, prime ^ idx) * (sigma 1 tail / prime ^ steps) := by
    intro debt
    let value := prime ^ steps * core
    have pos : 0 < value := Nat.mul_pos (pow_pos primeOk.pos _) positive
    have factor : prime ∣ value := divCore.trans (dvd_mul_left core (prime ^ steps))
    have repeatDiv : prime ^ 2 ∣ value := by
      rw [pow_two]
      exact Nat.mul_dvd_mul (dvd_pow_self prime nonzero.ne') divCore
    exact excludes value pos (rebuild primeOk divCore cop shape short band debt) prime
      (Nat.mem_primeFactors.mpr ⟨primeOk, factor, pos.ne'⟩) oddPrime repeatDiv
  constructor
  · intro prime core depth tail primeOk oddPrime pos divCore _ shape cop short band
    simpa using missing prime core depth tail 1 primeOk oddPrime (by decide) pos divCore shape cop short (by simpa using band)
  · intro prime core depth tail steps primeOk oddPrime atLeast pos divCore _ shape cop short band
    exact missing prime core depth tail steps primeOk oddPrime (by omega) pos divCore shape cop short band

theorem exactReduction : OMA.R_oeis_a074777_R1_H1_R1.H2 ↔ H1 ∧ H2 := ⟨necessary, fun both => main both.1 both.2⟩

end OMA.R_oeis_a074777_R1_H1_R1_H2_R1
