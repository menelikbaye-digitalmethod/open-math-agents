import OMAStatements.S_oeis_a338139
import Mathlib

namespace OMA.R_oeis_a338139_R2

/-- Indices one or two modulo four: find a Pell orbit candidate whose remainder
passes the sum-of-two-squares prime-factor test. Either orbit direction is allowed. -/
def H1 : Prop := ∀ size : ℕ, (size % 4 = 1 ∨ size % 4 = 2) →
  ∃ realPart coeff : ℤ, realPart ^ 2 - 17 * coeff ^ 2 = 1 ∧
  ∃ leftSteps rightSteps : ℕ,
    let left : ℤ × ℤ → ℤ × ℤ := fun point => (8 * point.1 - 26 * point.2, point.1 - 3 * point.2)
    let right : ℤ × ℤ → ℤ × ℤ := fun point => (26 * point.2 - 3 * point.1, 8 * point.2 - point.1)
    let point := (left^[leftSteps]) ((right^[rightSteps]) (realPart + 11 * coeff, 2 * coeff))
    let used := point.1.toNat ^ 2 + point.2.toNat ^ 2
    0 ≤ point.1 ∧ 0 ≤ point.2 ∧ used ≤ size ∧
      ∀ prime ∈ (size - used).primeFactors, prime % 4 = 3 → Even (padicValNat prime (size - used))

/-- Indices three modulo four: the remaining residue class has its own candidate search. -/
def H2 : Prop := ∀ size : ℕ, size % 4 = 3 →
  ∃ realPart coeff : ℤ, realPart ^ 2 - 17 * coeff ^ 2 = 1 ∧
  ∃ leftSteps rightSteps : ℕ,
    let left : ℤ × ℤ → ℤ × ℤ := fun point => (8 * point.1 - 26 * point.2, point.1 - 3 * point.2)
    let right : ℤ × ℤ → ℤ × ℤ := fun point => (26 * point.2 - 3 * point.1, 8 * point.2 - point.1)
    let point := (left^[leftSteps]) ((right^[rightSteps]) (realPart + 11 * coeff, 2 * coeff))
    let used := point.1.toNat ^ 2 + point.2.toNat ^ 2
    0 ≤ point.1 ∧ 0 ≤ point.2 ∧ used ≤ size ∧
      ∀ prime ∈ (size - used).primeFactors, prime % 4 = 3 → Even (padicValNat prime (size - used))

theorem removePower {first second : ℤ} {level : ℕ}
    (power : first ^ 2 + 26 * second ^ 2 - 11 * first * second = 2 ^ (level + 1)) :
    (∃ left right : ℤ, left ^ 2 + 26 * right ^ 2 - 11 * left * right = 2 ^ level ∧
      first = 8 * left - 26 * right ∧ second = left - 3 * right) ∨
    (∃ left right : ℤ, left ^ 2 + 26 * right ^ 2 - 11 * left * right = 2 ^ level ∧
      first = 26 * right - 3 * left ∧ second = 8 * right - left) := by
  by_cases firstEven : Even first
  · obtain ⟨half, eqHalf⟩ := firstEven
    refine Or.inl ⟨13 * second - 3 * half, 4 * second - half, ?_, ?_, ?_⟩
    · have identity : 2 * ((13 * second - 3 * half) ^ 2 + 26 * (4 * second - half) ^ 2 -
          11 * (13 * second - 3 * half) * (4 * second - half)) =
          first ^ 2 + 26 * second ^ 2 - 11 * first * second := by rw [eqHalf]; ring
      rw [power, pow_succ (2 : ℤ) level] at identity
      linarith
    · rw [eqHalf]; ring
    · ring
  obtain ⟨halfFirst, eqFirst⟩ := Int.not_even_iff_odd.mp firstEven
  rcases Int.even_or_odd second with evenSecond | oddSecond
  · obtain ⟨halfSecond, eqSecond⟩ := evenSecond
    have oddNorm : Odd (first ^ 2 + 26 * second ^ 2 - 11 * first * second) := by
      refine ⟨2 * halfFirst ^ 2 + 2 * halfFirst + 52 * halfSecond ^ 2 -
        22 * halfFirst * halfSecond - 11 * halfSecond, ?_⟩
      rw [eqFirst, eqSecond]; ring
    obtain ⟨val, parity⟩ := oddNorm
    rw [power, pow_succ (2 : ℤ) level] at parity
    omega
  · obtain ⟨halfSecond, eqSecond⟩ := oddSecond
    let left := 4 * first - 13 * second
    let right := halfFirst - 3 * halfSecond - 1
    refine Or.inr ⟨left, right, ?_, ?_, ?_⟩
    · have identity : 2 * (left ^ 2 + 26 * right ^ 2 - 11 * left * right) =
          first ^ 2 + 26 * second ^ 2 - 11 * first * second := by
        dsimp [left, right]; rw [eqFirst, eqSecond]; ring
      rw [power, pow_succ (2 : ℤ) level] at identity
      linarith
    · dsimp [left, right]; rw [eqFirst, eqSecond]; ring
    · dsimp [left, right]; rw [eqFirst, eqSecond]; ring

private theorem allOrbits (norm : ℤ × ℤ → ℤ) (left right : ℤ × ℤ → ℤ × ℤ)
    (commute : Function.Commute right left)
    (descend : ∀ level point, norm point = 2 ^ (level + 1) →
      ∃ pre, norm pre = 2 ^ level ∧ (point = left pre ∨ point = right pre)) :
    ∀ level point, norm point = 2 ^ level → ∃ seed, norm seed = 1 ∧ ∃ leftSteps rightSteps : ℕ,
      level = leftSteps + rightSteps ∧ point = (left^[leftSteps]) ((right^[rightSteps]) seed) := by
  intro level
  induction level with
  | zero =>
    intro point base
    exact ⟨point, by simpa using base, 0, 0, rfl, rfl⟩
  | succ level prior =>
    intro point power
    obtain ⟨pre, preNorm, step⟩ := descend level point power
    obtain ⟨seed, unit, countLeft, countRight, total, form⟩ := prior pre preNorm
    rcases step with isLeft | isRight
    · exact ⟨seed, unit, countLeft + 1, countRight, by omega, by rw [isLeft, form, Function.iterate_succ_apply']⟩
    · refine ⟨seed, unit, countLeft, countRight + 1, by omega, ?_⟩
      rw [isRight, form, Function.iterate_succ_apply']
      exact (commute.iterate_right countLeft) _

/-- Completeness: every signed integer pair of the desired norm is obtained by the
two commuting moves from a Pell seed, with exactly as many moves as the exponent. -/
theorem allCandidates {level : ℕ} {first second : ℤ}
    (power : first ^ 2 + 26 * second ^ 2 - 11 * first * second = 2 ^ level) :
    ∃ realPart coeff : ℤ, realPart ^ 2 - 17 * coeff ^ 2 = 1 ∧ ∃ leftSteps rightSteps : ℕ,
      level = leftSteps + rightSteps ∧
      (first, second) = ((fun point : ℤ × ℤ => (8 * point.1 - 26 * point.2, point.1 - 3 * point.2))^[leftSteps])
        (((fun point : ℤ × ℤ => (26 * point.2 - 3 * point.1, 8 * point.2 - point.1))^[rightSteps])
          (realPart + 11 * coeff, 2 * coeff)) := by
  let norm := fun point : ℤ × ℤ => point.1 ^ 2 + 26 * point.2 ^ 2 - 11 * point.1 * point.2
  let left := fun point : ℤ × ℤ => (8 * point.1 - 26 * point.2, point.1 - 3 * point.2)
  let right := fun point : ℤ × ℤ => (26 * point.2 - 3 * point.1, 8 * point.2 - point.1)
  have commute : Function.Commute right left := by
    intro point; apply Prod.ext <;> dsimp [right, left] <;> ring
  have descend : ∀ count point, norm point = 2 ^ (count + 1) →
      ∃ pre, norm pre = 2 ^ count ∧ (point = left pre ∨ point = right pre) := by
    intro count point eqNorm
    rcases removePower (first := point.1) (second := point.2) eqNorm with
      ⟨before, other, eqPre, eqFirst, eqSecond⟩ | ⟨before, other, eqPre, eqFirst, eqSecond⟩
    · exact ⟨(before, other), eqPre, Or.inl (Prod.ext eqFirst eqSecond)⟩
    · exact ⟨(before, other), eqPre, Or.inr (Prod.ext eqFirst eqSecond)⟩
  obtain ⟨seed, unit, leftSteps, rightSteps, total, form⟩ :=
    allOrbits norm left right commute descend level (first, second) power
  change seed.1 ^ 2 + 26 * seed.2 ^ 2 - 11 * seed.1 * seed.2 = 1 at unit
  have casted := congrArg (fun value : ℤ => (value : ZMod 2)) unit
  push_cast at casted
  have parity : ∀ x y : ZMod 2, x ^ 2 + 26 * y ^ 2 - 11 * x * y = 1 → y = 0 := by decide
  obtain ⟨coeff, eqCoeff⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd seed.2 2).mp (parity _ _ casted)
  let realPart := seed.1 - 11 * coeff
  have coordinates : (realPart + 11 * coeff, 2 * coeff) = seed := by
    apply Prod.ext
    · dsimp [realPart]; ring
    · exact eqCoeff.symm
  refine ⟨realPart, coeff, ?_, leftSteps, rightSteps, total, ?_⟩
  · rw [eqCoeff] at unit
    calc
      _ = seed.1 ^ 2 + 26 * (2 * coeff) ^ 2 - 11 * seed.1 * (2 * coeff) := by dsimp [realPart]; ring
      _ = 1 := unit
  · rw [coordinates]; exact form

/-- The seeds occurring in the two hypotheses are exactly the signed integer
powers of the explicit fundamental Pell unit. -/
theorem pellPowers (point : Pell.Solution₁ 17) :
    let generator : Pell.Solution₁ 17 := Pell.Solution₁.mk 33 8 (by norm_num)
    ∃ exponent : ℤ, point = generator ^ exponent ∨ point = -(generator ^ exponent) := by
  let generator : Pell.Solution₁ 17 := Pell.Solution₁.mk 33 8 (by norm_num)
  have fundamental : Pell.IsFundamental generator := by
    refine ⟨by change (1 : ℤ) < 33; decide, by change (0 : ℤ) < 8; decide, ?_⟩
    intro candidate above
    change 33 ≤ candidate.x
    by_contra! below
    let index : Fin 33 := ⟨candidate.x.toNat, by omega⟩
    have atIndex : (index.val : ℤ) = candidate.x := Int.toNat_of_nonneg (by omega)
    have castIndex := congrArg (fun value : ℤ => (value : ZMod 68)) atIndex
    have castNorm := congrArg (fun value : ℤ => (value : ZMod 68)) candidate.prop
    push_cast at castIndex castNorm
    have exclude : ∀ entry : Fin 33, 1 < entry.val → ∀ residue : ZMod 68,
        (entry.val : ZMod 68) ^ 2 - 17 * residue ^ 2 ≠ 1 := by decide +kernel
    have impossible := exclude index (by dsimp [index]; omega) (candidate.y : ZMod 68)
    rw [castIndex] at impossible
    exact impossible castNorm
  exact fundamental.eq_zpow_or_neg_zpow point

private theorem orbitNorm (norm : ℤ × ℤ → ℤ) (move : ℤ × ℤ → ℤ × ℤ)
    (doubles : ∀ point, norm (move point) = 2 * norm point) (seed : ℤ × ℤ) (steps : ℕ) :
    norm ((move^[steps]) seed) = 2 ^ steps * norm seed := by
  induction steps with
  | zero => simp
  | succ steps prior => rw [Function.iterate_succ_apply', doubles, prior, pow_succ]; ring

private theorem assemble {size steps : ℕ} {point : ℤ × ℤ}
    (firstNonneg : 0 ≤ point.1) (secondNonneg : 0 ≤ point.2)
    (power : point.1 ^ 2 + 26 * point.2 ^ 2 - 11 * point.1 * point.2 = 2 ^ steps)
    (bound : point.1.toNat ^ 2 + point.2.toNat ^ 2 ≤ size)
    (factors : let rest := size - (point.1.toNat ^ 2 + point.2.toNat ^ 2)
      ∀ prime ∈ rest.primeFactors, prime % 4 = 3 → Even (padicValNat prime rest)) :
    ∃ first second small big level : ℕ, small ≤ big ∧
      size = first ^ 2 + second ^ 2 + small ^ 2 + big ^ 2 ∧
      (first ^ 2 + 26 * second ^ 2 - 11 * first * second : ℤ) = 2 ^ level := by
  obtain ⟨left, right, remainder⟩ := Nat.eq_sq_add_sq_iff.mpr factors
  have total : size = point.1.toNat ^ 2 + point.2.toNat ^ 2 + left ^ 2 + right ^ 2 := by omega
  have totalPower : (point.1.toNat ^ 2 + 26 * point.2.toNat ^ 2 -
      11 * point.1.toNat * point.2.toNat : ℤ) = 2 ^ steps := by
    simpa only [Int.toNat_of_nonneg firstNonneg, Int.toNat_of_nonneg secondNonneg] using power
  by_cases order : left ≤ right
  · exact ⟨point.1.toNat, point.2.toNat, left, right, steps, order, total, totalPower⟩
  · exact ⟨point.1.toNat, point.2.toNat, right, left, steps, by omega, by omega, totalPower⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338139.main := by
  intro firstCases thirdCase size
  induction size using Nat.strong_induction_on with
  | h size smaller =>
    intro positive
    by_cases divisible : 4 ∣ size
    · obtain ⟨previous, copy⟩ := divisible
      obtain ⟨first, second, small, big, level, order, total, power⟩ :=
        smaller previous (by omega) (by omega)
      refine ⟨2 * first, 2 * second, 2 * small, 2 * big, level + 2, by omega, ?_, ?_⟩
      · rw [copy, total]; ring
      · push_cast
        calc
          _ = 4 * ((first : ℤ) ^ 2 + 26 * second ^ 2 - 11 * first * second) := by ring
          _ = _ := by rw [power, pow_add]; ring
    have candidates := if first : size % 4 = 1 ∨ size % 4 = 2 then firstCases size first else
      thirdCase size (by omega)
    obtain ⟨realPart, coeff, pell, leftSteps, rightSteps, firstNonneg, secondNonneg, bound, factors⟩ := candidates
    let left : ℤ × ℤ → ℤ × ℤ := fun point => (8 * point.1 - 26 * point.2, point.1 - 3 * point.2)
    let right : ℤ × ℤ → ℤ × ℤ := fun point => (26 * point.2 - 3 * point.1, 8 * point.2 - point.1)
    let norm : ℤ × ℤ → ℤ := fun point => point.1 ^ 2 + 26 * point.2 ^ 2 - 11 * point.1 * point.2
    let seed : ℤ × ℤ := (realPart + 11 * coeff, 2 * coeff)
    have unit : norm seed = 1 := by
      dsimp [norm, seed]
      calc
        _ = realPart ^ 2 - 17 * coeff ^ 2 := by ring
        _ = 1 := pell
    have leftDoubles : ∀ point, norm (left point) = 2 * norm point := by intro point; dsimp [norm, left]; ring
    have rightDoubles : ∀ point, norm (right point) = 2 * norm point := by intro point; dsimp [norm, right]; ring
    have power := orbitNorm norm left leftDoubles ((right^[rightSteps]) seed) leftSteps
    rw [orbitNorm norm right rightDoubles, unit, mul_one, ← pow_add] at power
    exact assemble (size := size) (steps := leftSteps + rightSteps)
      (point := (left^[leftSteps]) ((right^[rightSteps]) seed))
      firstNonneg secondNonneg power bound factors

end OMA.R_oeis_a338139_R2
