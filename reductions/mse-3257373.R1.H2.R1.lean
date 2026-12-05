import OMAReductions.R_mse_3257373_R1

/-!
# Two arithmetic tests for prime floors of zeta at negative integers

The defining Bernoulli recurrence settles all eligible indices below 35 other than 23.
For every later eligible index the positive floor is at least `63000001 * 4 ^ (index - 35)`.
This follows from the positive first term of the zeta series and a factorial lower bound.
A certified Bernoulli numerator residue below the denominator gives a divisor of the floor.

Only candidates with no divisor up to five million need further work. A prime candidate must
also have half-power of two congruent to either one or minus one. The two hypotheses request
a proper divisor in these separate cases. Passing both the preliminary sieve and one of the
half-power tests is not a primality certificate.
-/

-- Credit: @ordinarybob

namespace OMA.R_mse_3257373_R1_H2_R1

theorem real_value (index : ℕ) (positive : 0 < index) :
    (riemannZeta (-(index : ℂ))).re = ((-(bernoulli (index + 1)) / ((index : ℚ) + 1) : ℚ) : ℝ) := by
  have identity : riemannZeta (-(index : ℂ)) = ((-(bernoulli (index + 1)) / ((index : ℚ) + 1) : ℚ) : ℂ) := by
    rw [riemannZeta_neg_nat_eq_bernoulli', ← bernoulli_eq_bernoulli'_of_ne_one (show index + 1 ≠ 1 by omega)]
    simp
  rw [identity, Complex.ratCast_re]

theorem exact_floor (index : ℕ) (positive : 0 < index) :
    ⌊(riemannZeta (-(index : ℂ))).re⌋ = ((-(bernoulli (index + 1)) / ((index : ℚ) + 1) : ℚ)).num / ((-(bernoulli (index + 1)) / ((index : ℚ) + 1) : ℚ)).den := by
  rw [real_value index positive, Rat.floor_cast, Rat.floor_def']

theorem divisor_test {numerator denominator divisor : ℕ} (positive : 0 < denominator) :
    divisor ∣ numerator / denominator ↔ numerator % (denominator * divisor) < denominator := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mul_right_div_self]
  exact Nat.div_eq_zero_iff_lt positive

theorem factorial_le_scaled_value {index : ℕ} (residue : index % 4 = 3) :
    (index.factorial : ℝ) ≤ (2 : ℝ) ^ index * Real.pi ^ (index + 1) * (riemannZeta (-(index : ℂ))).re := by
  let half := 2 * (index / 4 + 1)
  have nonzero : half ≠ 0 := by dsimp [half]; omega
  have link : 2 * half = index + 1 := by dsimp [half]; omega
  have even : Even half := ⟨index / 4 + 1, by dsimp [half]; omega⟩
  have sign : (-1 : ℝ) ^ (half + 1) = -1 := by rw [pow_succ, even.neg_one_pow, one_mul]
  have series := hasSum_zeta_nat nonzero
  rw [sign, link, Nat.add_sub_cancel] at series
  have lower : (1 : ℝ) ≤ -1 * 2 ^ index * Real.pi ^ (index + 1) * (bernoulli (index + 1) : ℝ) /
      ((index + 1).factorial : ℝ) := by
    simpa using sum_le_hasSum ({1} : Finset ℕ) (fun number _ => by positivity) series
  have bound := (le_div_iff₀ (show (0 : ℝ) < (index + 1).factorial by positivity)).mp lower
  rw [Nat.factorial_succ] at bound
  push_cast at bound
  rw [real_value index (by omega)]
  simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [bound]

theorem factorial_margin {index : ℕ} (large : 35 ≤ index) :
    63000001 * 4 ^ (index - 35) * 2 ^ index * 4 ^ (index + 1) ≤ index.factorial := by
  induction index, large using Nat.le_induction with
  | base => decide +kernel
  | succ index large ih =>
    have shift : index + 1 - 35 = (index - 35) + 1 := by omega
    calc
      _ = 32 * (63000001 * 4 ^ (index - 35) * 2 ^ index * 4 ^ (index + 1)) := by
        rw [shift, pow_succ (4 : ℕ) (index - 35), pow_succ (2 : ℕ) index, pow_succ (4 : ℕ) (index + 1)]
        ring
      _ ≤ (index + 1) * index.factorial := Nat.mul_le_mul (by omega) ih
      _ = _ := (Nat.factorial_succ index).symm

theorem floor_growth {index : ℕ} (large : 35 ≤ index) (residue : index % 4 = 3) :
    ((63000001 * 4 ^ (index - 35) : ℕ) : ℤ) ≤ ⌊(riemannZeta (-(index : ℂ))).re⌋ := by
  apply Int.le_floor.mpr
  let margin : ℝ := ((63000001 * 4 ^ (index - 35) : ℕ) : ℝ)
  change margin ≤ _
  let scale : ℝ := (2 : ℝ) ^ index * Real.pi ^ (index + 1)
  have pos : 0 < scale := by dsimp [scale]; positivity
  have factorialBound : margin * (2 : ℝ) ^ index * 4 ^ (index + 1) ≤ index.factorial := by
    dsimp only [margin]
    exact_mod_cast factorial_margin large
  have scaleBound : scale * margin ≤ (index.factorial : ℝ) := calc
    _ = margin * (2 : ℝ) ^ index * Real.pi ^ (index + 1) := by dsimp [scale]; ring
    _ ≤ margin * (2 : ℝ) ^ index * 4 ^ (index + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [margin]; positivity)
      exact pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le _
    _ ≤ _ := factorialBound
  by_contra! smaller
  exact (not_lt_of_ge (scaleBound.trans (factorial_le_scaled_value residue))) (mul_lt_mul_of_pos_left smaller pos)

theorem small_indices {index : ℕ} (below : index < 35) (residue : index % 4 = 3) (except : index ≠ 23) :
    ∀ prime : ℕ, prime.Prime → ⌊(riemannZeta (-(index : ℂ))).re⌋ ≠ (prime : ℤ) := by
  let coeff : ℕ → ℚ := fun number => match number with
    | 0 => 1 | 1 => 1 / 2 | 2 => 1 / 6 | 4 => -1 / 30 | 6 => 1 / 42 | 8 => -1 / 30
    | 10 => 5 / 66 | 12 => -691 / 2730 | 14 => 7 / 6 | 16 => -3617 / 510
    | 18 => 43867 / 798 | 20 => -174611 / 330 | 22 => 854513 / 138 | 24 => -236364091 / 2730
    | 26 => 8553103 / 6 | 28 => -23749461029 / 870 | 30 => 8615841276005 / 14322
    | 32 => -7709321041217 / 510 | _ => 0
  have certificate : ∀ number : Fin 33, coeff number.val = 1 - ∑ part ∈ Finset.range number.val,
      (number.val.choose part : ℚ) / (number.val - part + 1) * coeff part := by decide +kernel
  have correct (number : ℕ) (inRange : number ≤ 32) : bernoulli' number = coeff number := by
    induction number using Nat.strong_induction_on with
    | h number ih =>
      calc
        _ = 1 - ∑ part ∈ Finset.range number, (number.choose part : ℚ) / (number - part + 1) * bernoulli' part :=
          bernoulli'_def number
        _ = 1 - ∑ part ∈ Finset.range number, (number.choose part : ℚ) / (number - part + 1) * coeff part := by
          congr 1
          apply Finset.sum_congr rfl
          intro part member
          have lt := Finset.mem_range.mp member
          rw [ih part lt (by omega)]
        _ = _ := (certificate ⟨number, by omega⟩).symm
  let ratio (number : ℕ) : ℚ := -(coeff (number + 1)) / ((number : ℚ) + 1)
  let floorVal (number : ℕ) : ℤ := (ratio number).num / (ratio number).den
  have table : ∀ number : Fin 35, number.val % 4 = 3 → number.val ≠ 23 →
      floorVal number.val = 0 ∨ floorVal number.val = 26 ∨ floorVal number.val = 974936 ∨
      floorVal number.val = 472384867 := by decide +kernel
  have coefficient : bernoulli (index + 1) = coeff (index + 1) :=
    (bernoulli_eq_bernoulli'_of_ne_one (by omega)).trans (correct _ (by omega))
  have equality : ⌊(riemannZeta (-(index : ℂ))).re⌋ = floorVal index := by
    rw [exact_floor index (by omega)]
    simp only [floorVal, ratio, coefficient]
  intro prime primeProof equal
  have matchValue := equality.symm.trans equal
  have forbid {left right : ℕ} (leftBig : 1 < left) (rightBig : 1 < right) (factor : prime = left * right) : False := by
    have divides : left ∣ prime := factor ▸ dvd_mul_right left right
    have smaller : left < prime := by rw [factor]; nlinarith
    rcases (Nat.dvd_prime primeProof).mp divides with one | same <;> omega
  have cases := table ⟨index, below⟩ residue except
  change floorVal index = 0 ∨ floorVal index = 26 ∨ floorVal index = 974936 ∨ floorVal index = 472384867 at cases
  rw [matchValue] at cases
  rcases cases with first | second | third | fourth
  · exact primeProof.ne_zero (by omega)
  · exact forbid (left := 2) (right := 13) (by decide) (by decide) (by omega)
  · exact forbid (left := 2) (right := 487468) (by decide) (by decide) (by omega)
  · exact forbid (left := 14489) (right := 32603) (by decide) (by decide) (by omega)

theorem exclude_small_primes {index prime : ℕ} (residue : index % 4 = 3) (except : index ≠ 23)
    (primeProof : prime.Prime) (small : prime ≤ 63000000) :
    ⌊(riemannZeta (-(index : ℂ))).re⌋ ≠ (prime : ℤ) := by
  by_cases early : index < 35
  · exact small_indices early residue except prime primeProof
  have bound := floor_growth (index := index) (by omega) residue
  have powerPos : 1 ≤ (4 : ℕ) ^ (index - 35) := by
    have positive : 0 < (4 : ℕ) ^ (index - 35) := pow_pos (by decide) _
    omega
  have numeric : (63000001 : ℕ) ≤ 63000001 * 4 ^ (index - 35) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 63000001 powerPos
  have converted : (63000001 : ℤ) ≤ ((63000001 * 4 ^ (index - 35) : ℕ) : ℤ) := by exact_mod_cast numeric
  intro equal
  rw [equal] at bound
  omega

theorem half_power_classes {prime : ℕ} (primeProof : prime.Prime) (big : 2 < prime) :
    (2 : ZMod prime) ^ ((prime - 1) / 2) = 1 ∨ (2 : ZMod prime) ^ ((prime - 1) / 2) = -1 := by
  let _ : Fact prime.Prime := ⟨primeProof⟩
  have twoNonzero : (2 : ZMod prime) ≠ 0 := by
    intro vanishes
    exact Nat.not_dvd_of_pos_of_lt (by decide) big ((ZMod.natCast_eq_zero_iff 2 prime).mp vanishes)
  obtain ⟨half, odd⟩ := primeProof.odd_of_ne_two (by omega)
  have exponent : (prime - 1) / 2 * 2 = prime - 1 := by omega
  apply sq_eq_one_iff.mp
  rw [← pow_mul, exponent, ZMod.pow_card_sub_one_eq_one twoNonzero]

def H1 : Prop :=
  ∀ index : ℕ, 35 ≤ index → index % 4 = 3 →
    let value : ℚ := -(bernoulli (index + 1)) / ((index : ℚ) + 1)
    let candidate := value.num.toNat / value.den
    (∀ divisor : ℕ, 2 ≤ divisor → divisor ≤ 5000000 →
      value.den ≤ value.num.toNat % (value.den * divisor)) →
    (2 : ZMod candidate) ^ ((candidate - 1) / 2) = 1 →
    ∃ divisor : ℕ, 5000000 < divisor ∧ divisor < candidate ∧
      value.num.toNat % (value.den * divisor) < value.den

def H2 : Prop :=
  ∀ index : ℕ, 35 ≤ index → index % 4 = 3 →
    let value : ℚ := -(bernoulli (index + 1)) / ((index : ℚ) + 1)
    let candidate := value.num.toNat / value.den
    (∀ divisor : ℕ, 2 ≤ divisor → divisor ≤ 5000000 →
      value.den ≤ value.num.toNat % (value.den * divisor)) →
    (2 : ZMod candidate) ^ ((candidate - 1) / 2) = -1 →
    ∃ divisor : ℕ, 5000000 < divisor ∧ divisor < candidate ∧
      value.num.toNat % (value.den * divisor) < value.den

theorem main : H1 → H2 → OMA.R_mse_3257373_R1.H2 := by
  intro plus minus index residue except prime primeProof equal
  change ⌊(riemannZeta (-(index : ℂ))).re⌋ = (prime : ℤ) at equal
  have late : 35 ≤ index := by
    by_contra! early
    exact small_indices early residue except prime primeProof equal
  have large : 63000000 < prime := by
    by_contra! small
    exact exclude_small_primes residue except primeProof small equal
  let value : ℚ := -(bernoulli (index + 1)) / ((index : ℚ) + 1)
  let candidate := value.num.toNat / value.den
  have quotient : value.num / (value.den : ℤ) = (prime : ℤ) :=
    (exact_floor index (by omega)).symm.trans equal
  have numNonneg : 0 ≤ value.num := by
    by_contra! negative
    have bad := Int.ediv_neg_of_neg_of_pos negative (show (0 : ℤ) < value.den by exact_mod_cast value.den_pos)
    omega
  have candidateEq : candidate = prime := by
    apply Int.ofNat_inj.mp
    change ((value.num.toNat / value.den : ℕ) : ℤ) = (prime : ℤ)
    rw [Int.natCast_ediv, Int.toNat_of_nonneg numNonneg]
    exact quotient
  have survives (divisor : ℕ) (lower : 2 ≤ divisor) (upper : divisor ≤ 5000000) :
      value.den ≤ value.num.toNat % (value.den * divisor) := by
    by_contra! hit
    have divides : divisor ∣ prime := candidateEq ▸ (divisor_test value.den_pos).mpr hit
    rcases (Nat.dvd_prime primeProof).mp divides with one | same <;> omega
  have classes : (2 : ZMod candidate) ^ ((candidate - 1) / 2) = 1 ∨
      (2 : ZMod candidate) ^ ((candidate - 1) / 2) = -1 := by
    rw [candidateEq]
    exact half_power_classes primeProof (by omega)
  obtain ⟨divisor, lower, upper, hit⟩ := classes.elim (plus index late residue survives)
    (minus index late residue survives)
  change divisor < candidate at upper
  rw [candidateEq] at upper
  have divides : divisor ∣ prime := candidateEq ▸ (divisor_test value.den_pos).mpr hit
  rcases (Nat.dvd_prime primeProof).mp divides with one | same <;> omega

end OMA.R_mse_3257373_R1_H2_R1
