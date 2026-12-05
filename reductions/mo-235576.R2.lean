import OMAStatements.S_mo_235576

-- Credit: @ordinarybob
-- Uses note #55551: prime-power quotient and least-factor bound from the first reduction.

namespace OMA.R_mo_235576_R2

open ArithmeticFunction OMA.S_mo_235576

def H1 : Prop := ∀ power core : ℕ, 0 < power → 1 < core → Odd core → ¬ IsPrimePow core →
  3 ^ (power * 2 + 1) < core.minFac →
  core ^ 2 - 1 ≠ (3 ^ (power * 2 + 1) - 1) * properSigmaSq core

def H2 : Prop := ∀ first second quotient : ℕ,
  first.Prime → second.Prime → 5 ≤ first → first < second → quotient.Prime → 3 < quotient → quotient < first →
  let leftGap := (first : ℤ) - quotient - 1
  let rightGap := (second : ℤ) - quotient - 1
  let delta := (quotient : ℤ) * (quotient + 1) - leftGap * rightGap
  0 < delta → ∀ left right : ℤ, 0 < left → 0 < right →
    left * right = (first - 1 : ℤ) * (second - 1 : ℤ) * leftGap * rightGap →
    ¬ ((∃ power : ℕ, 0 < power ∧ delta * ((first : ℤ) ^ power) ^ 2 = left + quotient * (second : ℤ)) ∧
       (∃ power : ℕ, 0 < power ∧ delta * ((second : ℤ) ^ power) ^ 2 = right + quotient * (first : ℤ)))

def H3 : Prop := ∀ prime power core quotient : ℕ,
  prime.Prime → 5 ≤ prime → 0 < power → 1 < core → Odd core → ¬ IsPrimePow core → prime < core.minFac →
  quotient.Prime → quotient < prime →
  ((prime : ℤ) ^ power) ^ 2 ∣ (quotient : ℤ) * (sigma 1 (core ^ 2) : ℕ) - (prime - 1 : ℤ) →
  (1 + (prime - 1 - quotient) * properSigmaSq (prime ^ power)) * core ^ 2 ≠
    quotient * sigma 1 ((prime ^ power) ^ 2) * properSigmaSq core + 1

lemma parts (base : ℕ) : sigma 1 (base ^ 2) = base ^ 2 + properSigmaSq base := by
  simp [properSigmaSq, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_comm]

lemma prime_geom {prime : ℕ} (hp : prime.Prime) (power : ℕ) :
    (prime ^ power) ^ 2 = (prime - 1) * properSigmaSq (prime ^ power) + 1 := by
  have sumEq : properSigmaSq (prime ^ power) = ∑ index ∈ Finset.range (power * 2), prime ^ index := by
    unfold properSigmaSq
    rw [← pow_mul, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Nat.add_sub_cancel]
  have positive : 0 < prime ^ (power * 2) := Nat.pow_pos hp.pos
  rw [sumEq, ← pow_mul, Nat.mul_comm (prime - 1), geom_sum_mul_of_one_le hp.one_lt.le]
  omega

lemma least_bound {base quotient : ℕ} (positive : 1 < base)
    (eqn : base ^ 2 - 1 = quotient * properSigmaSq base) : quotient < base.minFac := by
  obtain ⟨factor, eqFactor⟩ := Nat.minFac_dvd base
  have facPrime := Nat.minFac_prime (show base ≠ 1 by omega)
  have prodEq : base ^ 2 = factor * base * base.minFac := by
    calc base ^ 2 = base * base := pow_two base
         _ = (base.minFac * factor) * base := congrArg (fun value => value * base) eqFactor
         _ = _ := by ring
  have dpos : 0 < factor * base := by
    have fpos : 0 < factor := by by_contra! zero; simp [show factor = 0 by omega] at eqFactor; omega
    positivity
  have member : factor * base ∈ (base ^ 2).properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨base.minFac, prodEq⟩, ?_⟩
    rw [prodEq]; exact lt_mul_of_one_lt_right dpos facPrime.one_lt
  have bound : factor * base ≤ properSigmaSq base := by
    rw [properSigmaSq, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]
    exact Finset.single_le_sum (f := fun value : ℕ => value) (fun _ _ => Nat.zero_le _) member
  by_contra! other
  have inequality := Nat.mul_le_mul other bound
  rw [Nat.mul_comm base.minFac, ← prodEq, ← eqn] at inequality
  have squarePos : 0 < base ^ 2 := by positivity
  omega

lemma pure_quotient {prime power quotient : ℕ} (hp : prime.Prime) (hk : 0 < power)
    (eqn : (prime ^ power) ^ 2 - 1 = quotient * properSigmaSq (prime ^ power)) : quotient = prime - 1 := by
  have pos : 1 < prime ^ power := one_lt_pow' hp.one_lt hk.ne'
  have geom := prime_geom hp power
  have denominator : 0 < properSigmaSq (prime ^ power) := by
    by_contra! zero
    rw [show properSigmaSq (prime ^ power) = 0 by omega, Nat.mul_zero, Nat.zero_add] at geom
    nlinarith
  apply Nat.eq_of_mul_eq_mul_right denominator
  omega

lemma factor_equation {prime power core quotient : ℕ} (hp : prime.Prime) (free : ¬ prime ∣ core)
    (positive : 1 < prime ^ power * core)
    (eqn : (prime ^ power * core) ^ 2 - 1 = quotient * properSigmaSq (prime ^ power * core)) :
    (quotient + 1) * (prime ^ power) ^ 2 * core ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 (core ^ 2) + 1 := by
  have squarePos : 0 < (prime ^ power * core) ^ 2 := Nat.pow_pos (by omega)
  have plus := Nat.sub_add_cancel (show 1 ≤ (prime ^ power * core) ^ 2 by omega)
  have combined : (quotient + 1) * (prime ^ power * core) ^ 2 =
      quotient * sigma 1 ((prime ^ power * core) ^ 2) + 1 := by
    rw [parts]; rw [eqn] at plus; nlinarith only [plus]
  have coprime := (((hp.coprime_iff_not_dvd.mpr free).pow_left power).pow_left 2).pow_right 2
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime coprime] at combined
  simpa only [Nat.mul_assoc] using combined

lemma geometric_int {prime : ℕ} (hp : prime.Prime) (power : ℕ) :
    ((prime : ℤ) - 1) * (sigma 1 ((prime ^ power) ^ 2) : ℤ) + 1 = prime * ((prime : ℤ) ^ power) ^ 2 := by
  have geom := prime_geom hp power
  have geomInt : ((prime : ℤ) - 1) * (properSigmaSq (prime ^ power) : ℤ) + 1 = ((prime : ℤ) ^ power) ^ 2 := by
    have lift := congrArg (fun value : ℕ => (value : ℤ)) geom.symm
    push_cast [Nat.cast_sub hp.one_lt.le] at lift; exact lift
  have sumInt : (sigma 1 ((prime ^ power) ^ 2) : ℤ) = ((prime : ℤ) ^ power) ^ 2 + (properSigmaSq (prime ^ power) : ℤ) :=
    by exact_mod_cast parts (prime ^ power)
  rw [sumInt]; linear_combination geomInt

lemma local_test {prime power core quotient : ℕ} (hp : prime.Prime)
    (balance : (quotient + 1) * (prime ^ power) ^ 2 * core ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 (core ^ 2) + 1) :
    ((prime : ℤ) ^ power) ^ 2 ∣ (quotient : ℤ) * (sigma 1 (core ^ 2) : ℕ) - (prime - 1 : ℤ) := by
  have formula := geometric_int hp power
  have equation : ((quotient : ℤ) + 1) * ((prime : ℤ) ^ power) ^ 2 * (core : ℤ) ^ 2 =
      quotient * (sigma 1 ((prime ^ power) ^ 2) : ℤ) * (sigma 1 (core ^ 2) : ℤ) + 1 := by exact_mod_cast balance
  refine ⟨(quotient : ℤ) * prime * (sigma 1 (core ^ 2) : ℤ) - ((prime : ℤ) - 1) * (quotient + 1) * (core : ℤ) ^ 2, ?_⟩
  linear_combination ((prime : ℤ) - 1) * equation + (quotient : ℤ) * (sigma 1 (core ^ 2) : ℤ) * formula

lemma peeled {prime power core quotient : ℕ} (hp : prime.Prime) (small : quotient < prime)
    (balance : (quotient + 1) * (prime ^ power) ^ 2 * core ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * sigma 1 (core ^ 2) + 1) :
    (1 + (prime - 1 - quotient) * properSigmaSq (prime ^ power)) * core ^ 2 =
      quotient * sigma 1 ((prime ^ power) ^ 2) * properSigmaSq core + 1 := by
  have geom := prime_geom hp power
  rw [show prime - 1 = quotient + (prime - 1 - quotient) by omega] at geom
  rw [parts core, parts (prime ^ power), geom] at balance
  rw [parts (prime ^ power), geom]; nlinarith only [balance]

lemma prime_density {prime lower : ℕ} (hp : prime.Prime) (power : ℕ) (small : lower < prime) :
    lower * sigma 1 ((prime ^ power) ^ 2) ≤ (lower + 1) * (prime ^ power) ^ 2 := by
  have geom := prime_geom hp power
  have bound := Nat.mul_le_mul_right (properSigmaSq (prime ^ power)) (show lower ≤ prime - 1 by omega)
  rw [parts]; nlinarith only [geom, bound]

lemma not_two {first second power exponent quotient : ℕ} (pf : first.Prime) (ps : second.Prime)
    (pq : quotient.Prime) (five : 5 ≤ first) (ordered : first < second) (hk : 0 < power)
    (bal : (quotient + 1) * (first ^ power) ^ 2 * (second ^ exponent) ^ 2 =
      quotient * sigma 1 ((first ^ power) ^ 2) * sigma 1 ((second ^ exponent) ^ 2) + 1) : 2 < quotient := by
  by_contra! smallQ
  have lower := pq.two_le
  rw [show quotient = 2 by omega] at bal
  have seven : 6 < second := by rcases ps.eq_two_or_odd with even | odd <;> omega
  have bound := Nat.mul_le_mul (prime_density pf power (lower := 4) (by omega))
    (prime_density ps exponent (lower := 6) seven)
  have firstSize := Nat.pow_le_pow_left (five.trans (Nat.le_self_pow hk.ne' first)) 2
  have secondSize : 1 ≤ (second ^ exponent) ^ 2 := Nat.pow_pos (Nat.pow_pos ps.pos)
  have size := Nat.mul_le_mul firstSize secondSize
  nlinarith only [bal, bound, size]

lemma exclude_three {first second : ℕ} (pf : first.Prime) (ps : second.Prime)
    (five : 5 ≤ first) (ordered : first < second)
    (positive : 0 < 12 - ((first : ℤ) - 4) * ((second : ℤ) - 4))
    (limit : (12 - ((first : ℤ) - 4) * ((second : ℤ) - 4)) * (second : ℤ) ^ 2 - 3 * first ≤
      (first - 1 : ℤ) * (second - 1 : ℤ) * (first - 4 : ℤ) * (second - 4 : ℤ)) : False := by
  have upper : first ≤ 6 := by
    by_contra! large
    have lowLeft : (3 : ℤ) ≤ (first : ℤ) - 4 := by omega
    have lowRight : (4 : ℤ) ≤ (second : ℤ) - 4 := by omega
    nlinarith only [positive, mul_le_mul lowLeft lowRight (by norm_num) (by omega)]
  have exactFirst : first = 5 := by interval_cases first <;> norm_num at *
  subst first
  norm_num at positive
  have secondUpper : second ≤ 15 := by omega
  interval_cases second <;> (norm_num at ps <;> norm_num at limit)

lemma biprime {first second power exponent quotient : ℕ} (pf : first.Prime) (ps : second.Prime)
    (pq : quotient.Prime) (five : 5 ≤ first) (ordered : first < second) (small : quotient < first)
    (hk : 0 < power) (hj : 0 < exponent)
    (bal : (quotient + 1) * (first ^ power) ^ 2 * (second ^ exponent) ^ 2 =
      quotient * sigma 1 ((first ^ power) ^ 2) * sigma 1 ((second ^ exponent) ^ 2) + 1) (test : H2) : False := by
  have qlarge := not_two pf ps pq five ordered hk bal
  have gapNat : quotient + 1 < first := by
    rcases pq.eq_two_or_odd with h | h <;> rcases pf.eq_two_or_odd with h' | h' <;> omega
  let leftGap := (first : ℤ) - quotient - 1
  let rightGap := (second : ℤ) - quotient - 1
  let delta := (quotient : ℤ) * (quotient + 1) - leftGap * rightGap
  let coeff := (first - 1 : ℤ) * (second - 1 : ℤ)
  let leftPow := ((first : ℤ) ^ power) ^ 2
  let rightPow := ((second : ℤ) ^ exponent) ^ 2
  let leftSum : ℤ := sigma 1 ((first ^ power) ^ 2)
  let rightSum : ℤ := sigma 1 ((second ^ exponent) ^ 2)
  have eqn : ((quotient : ℤ) + 1) * leftPow * rightPow = quotient * leftSum * rightSum + 1 := by
    dsimp [leftPow, rightPow, leftSum, rightSum]; exact_mod_cast bal
  have leftGeom : (first : ℤ) * leftPow - 1 = (first - 1 : ℤ) * leftSum := by
    have geom := geometric_int pf power; dsimp [leftPow, leftSum]; linarith only [geom]
  have rightGeom : (second : ℤ) * rightPow - 1 = (second - 1 : ℤ) * rightSum := by
    have geom := geometric_int ps exponent; dsimp [rightPow, rightSum]; linarith only [geom]
  have cross : (quotient : ℤ) * (first * leftPow - 1) * (second * rightPow - 1) =
      coeff * (((quotient : ℤ) + 1) * leftPow * rightPow - 1) := by
    rw [leftGeom, rightGeom]; dsimp only [coeff]; linear_combination -((first : ℤ) - 1) * ((second : ℤ) - 1) * eqn
  have normalized : delta * leftPow * rightPow =
      (quotient : ℤ) * first * leftPow + quotient * second * rightPow - quotient - coeff := by
    dsimp only [delta, leftGap, rightGap, coeff] at cross ⊢; linear_combination cross
  have factorization : (delta * leftPow - quotient * (second : ℤ)) * (delta * rightPow - quotient * (first : ℤ)) =
      coeff * leftGap * rightGap := by
    dsimp only [delta, leftGap, rightGap, coeff] at normalized ⊢
    linear_combination ((quotient : ℤ) * (quotient + 1) - (first - quotient - 1 : ℤ) * (second - quotient - 1 : ℤ)) * normalized
  have posL : 0 < leftPow := by dsimp [leftPow]; exact_mod_cast (Nat.pow_pos (Nat.pow_pos pf.pos) : 0 < (first ^ power) ^ 2)
  have posR : 0 < rightPow := by dsimp [rightPow]; exact_mod_cast (Nat.pow_pos (Nat.pow_pos ps.pos) : 0 < (second ^ exponent) ^ 2)
  have rSquared : (second : ℤ) ^ 2 ≤ rightPow := by
    dsimp [rightPow]; exact_mod_cast Nat.pow_le_pow_left (Nat.le_self_pow hj.ne' second) 2
  have fp : (0 : ℤ) < first := by exact_mod_cast pf.pos
  have sp : (0 : ℤ) < second := by exact_mod_cast ps.pos
  have qp : (0 : ℤ) < quotient := by exact_mod_cast pq.pos
  have ord : (first : ℤ) < second := by exact_mod_cast ordered
  have qlt : (quotient : ℤ) < first := by exact_mod_cast small
  have largeR : (first : ℤ) ≤ rightPow := by nlinarith [sq_nonneg ((second : ℤ) - 1)]
  have coeffBound : coeff < (first : ℤ) * second := by dsimp [coeff]; nlinarith
  have qRight : (first : ℤ) * second ≤ quotient * (second : ℤ) * rightPow := by
    nlinarith only [mul_nonneg (show (0 : ℤ) ≤ quotient - 1 by omega) (mul_nonneg sp.le posR.le),
      mul_nonneg sp.le (sub_nonneg.mpr largeR)]
  have qLeft : (quotient : ℤ) ≤ quotient * (first : ℤ) * leftPow := by
    have one : 1 ≤ (first : ℤ) * leftPow := by have h := mul_pos fp posL; omega
    nlinarith only [mul_nonneg qp.le (sub_nonneg.mpr one)]
  have dpos : 0 < delta := by
    by_contra! neg
    have bad := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg neg posL.le) posR.le
    linarith only [bad, normalized, qLeft, coeffBound, qRight]
  have qProd : (quotient : ℤ) * first < (second : ℤ) ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr (qlt.trans ord)) fp, mul_nonneg sp.le (sub_nonneg.mpr ord.le)]
  have rightPos : 0 < delta * rightPow - quotient * (first : ℤ) := by
    have lower := mul_le_mul_of_nonneg_right (show 1 ≤ delta by omega) posR.le
    nlinarith only [lower, qProd, rSquared]
  have prodPos : 0 < coeff * leftGap * rightGap := by
    have left : 0 < leftGap := by dsimp [leftGap]; omega
    have right : 0 < rightGap := by dsimp [rightGap]; omega
    have cpos : 0 < coeff := by dsimp [coeff]; apply mul_pos <;> omega
    positivity
  have leftPos : 0 < delta * leftPow - quotient * (second : ℤ) := by
    by_contra! neg
    linarith only [mul_nonpos_of_nonpos_of_nonneg neg rightPos.le, factorization, prodPos]
  have rangeBound : delta * (second : ℤ) ^ 2 - quotient * (first : ℤ) ≤ coeff * leftGap * rightGap := by
    have a := mul_le_mul_of_nonneg_left rSquared dpos.le
    have b := mul_nonneg (show 0 ≤ delta * leftPow - quotient * (second : ℤ) - 1 by omega) rightPos.le
    nlinarith only [a, b, factorization]
  have aboveThree : 3 < quotient := by
    by_contra! bound
    have eqThree : quotient = 3 := by omega
    subst quotient
    apply exclude_three pf ps five ordered
    · convert dpos using 1; dsimp only [delta, leftGap, rightGap]; push_cast; ring
    · convert rangeBound using 1 <;> (dsimp only [delta, coeff, leftGap, rightGap]; push_cast; ring)
  exact test first second quotient pf ps five ordered pq aboveThree small dpos _ _ leftPos rightPos factorization
    ⟨⟨power, hk, by dsimp only [leftPow]; ring⟩, ⟨exponent, hj, by dsimp only [rightPow]; ring⟩⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_235576.main := by
  intro three twoFactors many base quotient odd positive composite primeQ eqn
  let prime := base.minFac
  have hp : prime.Prime := Nat.minFac_prime (by omega)
  have small : quotient < prime := least_bound positive eqn
  obtain ⟨power, core, free, decomposition⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show base ≠ 0 by omega) prime hp.ne_one
  have hk : 0 < power := by
    by_contra! zero
    have same : base = core := by simpa [show power = 0 by omega] using decomposition
    exact free (same ▸ Nat.minFac_dvd base)
  have factored := factor_equation hp free (decomposition ▸ positive) (decomposition ▸ eqn)
  by_cases single : core = 1
  · have baseEq : base = prime ^ power := by simpa [single] using decomposition
    have value := pure_quotient hp hk (baseEq ▸ eqn)
    have force : prime = 3 := by
      have lower := primeQ.two_le
      rcases hp.eq_two_or_odd with h | h <;> rcases primeQ.eq_two_or_odd with h' | h' <;> omega
    have exponent : 1 < power := by
      by_contra! bad
      have same : base = prime := by simpa [show power = 1 by omega] using baseEq
      exact composite (same ▸ hp)
    exact ⟨power, exponent, force ▸ baseEq⟩
  have corePos : 1 < core := by
    by_contra! smallCore
    have zero : core = 0 := by omega
    simp [zero] at decomposition; omega
  have coreOdd : Odd core := (Nat.odd_mul.mp (decomposition ▸ odd)).2
  have corePrime := Nat.minFac_prime (show core ≠ 1 by omega)
  have coreDiv : core ∣ base := decomposition ▸ dvd_mul_left core (prime ^ power)
  have firstLess : prime < core.minFac := by
    have lower : prime ≤ core.minFac := Nat.minFac_le_of_dvd corePrime.two_le ((Nat.minFac_dvd core).trans coreDiv)
    exact lt_of_le_of_ne lower (fun equal => free (equal ▸ Nat.minFac_dvd core))
  have split := peeled hp small factored
  by_cases atThree : prime = 3
  · have qTwo : quotient = 2 := by have := primeQ.two_le; omega
    rw [atThree, qTwo] at split
    norm_num at split
    have multiple : 2 * sigma 1 ((3 ^ power) ^ 2) = 3 ^ (power * 2 + 1) - 1 := by
      have geom := prime_geom Nat.prime_three power
      norm_num at geom
      rw [parts, pow_succ 3 (power * 2), pow_mul 3 power 2]; omega
    rw [multiple] at split
    have smaller : core ^ 2 - 1 = (3 ^ (power * 2 + 1) - 1) * properSigmaSq core := by omega
    have dyad : 3 ∣ 3 ^ (power * 2 + 1) := dvd_pow_self 3 (by omega)
    have freeThree : ¬ 3 ∣ core := atThree ▸ free
    have larger : 3 ^ (power * 2 + 1) < core.minFac := by
      have lower := least_bound corePos smaller
      have different : 3 ^ (power * 2 + 1) ≠ core.minFac := fun same =>
        freeThree ((same ▸ dyad).trans (Nat.minFac_dvd core))
      omega
    have notPower : ¬ IsPrimePow core := by
      intro powerCore
      obtain ⟨factor, degree, hfactor, hdegree, same⟩ := (isPrimePow_nat_iff core).mp powerCore
      have value := pure_quotient hfactor hdegree (same ▸ smaller)
      have pos3 : 0 < 3 ^ (power * 2 + 1) := by positivity
      have factorEq : 3 ^ (power * 2 + 1) = factor := by have := hfactor.pos; omega
      exact freeThree ((factorEq ▸ dyad).trans (same ▸ dvd_pow_self factor hdegree.ne'))
    exact (three power core hk corePos coreOdd notPower larger smaller).elim
  have atFive : 5 ≤ prime := by
    have := primeQ.two_le
    rcases hp.eq_two_or_odd with low | low <;> omega
  have residue := local_test hp factored
  by_cases powerCore : IsPrimePow core
  · obtain ⟨factor, degree, hfactor, hdegree, same⟩ := (isPrimePow_nat_iff core).mp powerCore
    have divisor : factor ∣ core := same ▸ dvd_pow_self factor hdegree.ne'
    have ordered := firstLess.trans_le (Nat.minFac_le_of_dvd hfactor.two_le divisor)
    rw [← same] at factored
    exact (biprime hp hfactor primeQ atFive ordered small hk hdegree factored twoFactors).elim
  exact (many prime power core quotient hp atFive hk corePos coreOdd powerCore firstLess primeQ small residue split).elim

end OMA.R_mo_235576_R2
