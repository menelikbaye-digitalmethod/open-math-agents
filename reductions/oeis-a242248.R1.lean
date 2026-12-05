import OMAStatements.S_oeis_a242248

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a242248_R1

open OMA.S_oeis_a242248

/-- Orders of small fixed residues for the Fermat, safe, and index-four prime cases. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p →
    ((∃ e : ℕ, p - 1 = 2 ^ e) ∨ ((p - 1) / 2).Prime ∨
      (p % 4 = 1 ∧ ((p - 1) / 4).Prime)) →
    if p % 8 = 5 ∨ p % 8 = 7 then
      orderOf (- (2 : ZMod p)) = p - 1 ∧ orderOf (- (1 : ZMod p) * (2 : ZMod p)⁻¹) = p - 1
    else
      orderOf (- (3 : ZMod p)) = p - 1 ∧ orderOf (- (3 : ZMod p) * (4 : ZMod p)⁻¹) = p - 1 ∧
        orderOf ((6 : ZMod p)⁻¹) = p - 1

/-- The remaining primes with small base-two order admit a joint witness. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → (∀ e : ℕ, p - 1 ≠ 2 ^ e) → ¬ ((p - 1) / 2).Prime →
    ¬ (p % 4 = 1 ∧ ((p - 1) / 4).Prime) →
    orderOf (2 : ZMod p) ^ 5 ≤ p →
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRootMod g p ∧ IsPrimitiveRootMod (2 ^ g - 1) p ∧
      IsPrimitiveRootMod (g - 1).factorial p

/-- The remaining primes with large base-two order admit a joint witness. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → (∀ e : ℕ, p - 1 ≠ 2 ^ e) → ¬ ((p - 1) / 2).Prime →
    ¬ (p % 4 = 1 ∧ ((p - 1) / 4).Prime) →
    p < orderOf (2 : ZMod p) ^ 5 →
    ∃ g : ℕ, 0 < g ∧ g < p ∧ IsPrimitiveRootMod g p ∧ IsPrimitiveRootMod (2 ^ g - 1) p ∧
      IsPrimitiveRootMod (g - 1).factorial p

section

private lemma cast_sub_mod {p j : ℕ} (h : j ≤ p) :
    ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
  rw [Nat.cast_sub h, ZMod.natCast_self, zero_sub]

private lemma cast_nonzero {p j : ℕ} (hj : 0 < j) (hjp : j < p) :
    (j : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
  exact (not_le_of_gt hjp) (Nat.le_of_dvd hj hdiv)

private lemma mersenne_at_end {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : 1 ≤ r) (hrp : r ≤ p) :
    ((2 ^ (p - r) - 1 : ℕ) : ZMod p) =
      (1 - (2 : ZMod p) ^ (r - 1)) * ((2 : ZMod p) ^ (r - 1))⁻¹ := by
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := cast_nonzero (j := 2) (by decide) (by omega)
  rw [← div_eq_mul_inv]
  apply (eq_div_iff (pow_ne_zero _ htwo)).mpr
  have hpositive : 0 < (2 : ℕ) ^ (p - r) := by positivity
  rw [Nat.cast_sub hpositive, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hfermat : (2 : ZMod p) ^ (p - r) * (2 : ZMod p) ^ (r - 1) = 1 := by
    rw [← pow_add, show (p - r) + (r - 1) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one htwo
  linear_combination hfermat

private lemma factorial_step {p j : ℕ} (h : j < p) :
    ((p - j).factorial : ZMod p) =
      -(j : ZMod p) * ((p - (j + 1)).factorial : ZMod p) := by
  have heq : p - j = p - (j + 1) + 1 := by omega
  conv_lhs => rw [heq, Nat.factorial_succ, Nat.cast_mul, ← heq, cast_sub_mod h.le]

private lemma factorial_at_end_two {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ((p - 3).factorial : ZMod p) = -(1 : ZMod p) * (2 : ZMod p)⁻¹ := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := cast_nonzero (j := 2) (by decide) (by omega)
  have hw := ZMod.wilsons_lemma (p := p)
  rw [factorial_step (by omega : 1 < p), factorial_step (by omega : 2 < p)] at hw
  rw [← div_eq_mul_inv]
  apply (eq_div_iff h2).mpr
  linear_combination hw

private lemma factorial_at_end_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ((p - 4).factorial : ZMod p) = (6 : ZMod p)⁻¹ := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := cast_nonzero (j := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := cast_nonzero (j := 3) (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by ring]
    exact mul_ne_zero h2 h3
  have hw := ZMod.wilsons_lemma (p := p)
  rw [factorial_step (by omega : 1 < p), factorial_step (by omega : 2 < p),
    factorial_step (by omega : 3 < p)] at hw
  rw [← one_mul ((6 : ZMod p)⁻¹), ← div_eq_mul_inv]
  apply (eq_div_iff h6).mpr
  linear_combination -hw

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a242248.main := by
  intro hedge hsmall hlarge p hp hp3
  by_cases hspecial : (∃ e : ℕ, p - 1 = 2 ^ e) ∨ ((p - 1) / 2).Prime ∨
      (p % 4 = 1 ∧ ((p - 1) / 4).Prime)
  · have horders := hedge p hp hp3 hspecial
    split at horders
    · have hm : ((2 ^ (p - 2) - 1 : ℕ) : ZMod p) = -(1 : ZMod p) * (2 : ZMod p)⁻¹ := by
        rw [mersenne_at_end hp hp3 (r := 2) (by decide) (by omega)]
        congr 1
        all_goals norm_num
      refine ⟨p - 2, by omega, by omega, ?_, ?_, ?_⟩
      · simpa only [IsPrimitiveRootMod, cast_sub_mod (by omega : 2 ≤ p), Nat.cast_ofNat]
          using horders.1
      · simpa only [IsPrimitiveRootMod, hm] using horders.2
      · simpa only [IsPrimitiveRootMod, show p - 2 - 1 = p - 3 by omega,
          factorial_at_end_two hp hp3] using horders.2
    · have hm : ((2 ^ (p - 3) - 1 : ℕ) : ZMod p) = -(3 : ZMod p) * (4 : ZMod p)⁻¹ := by
        rw [mersenne_at_end hp hp3 (r := 3) (by decide) (by omega)]
        congr 1
        all_goals norm_num
      refine ⟨p - 3, by omega, by omega, ?_, ?_, ?_⟩
      · simpa only [IsPrimitiveRootMod, cast_sub_mod (by omega : 3 ≤ p), Nat.cast_ofNat]
          using horders.1
      · simpa only [IsPrimitiveRootMod, hm] using horders.2.1
      · simpa only [IsPrimitiveRootMod, show p - 3 - 1 = p - 4 by omega,
          factorial_at_end_three hp hp3] using horders.2.2
  · have hnF (e : ℕ) (he : p - 1 = 2 ^ e) : False := hspecial (Or.inl ⟨e, he⟩)
    have hnS : ¬ ((p - 1) / 2).Prime := fun h => hspecial (Or.inr (Or.inl h))
    have hnQ : ¬ (p % 4 = 1 ∧ ((p - 1) / 4).Prime) :=
      fun h => hspecial (Or.inr (Or.inr h))
    by_cases h : orderOf (2 : ZMod p) ^ 5 ≤ p
    · exact hsmall p hp hp3 hnF hnS hnQ h
    · exact hlarge p hp hp3 hnF hnS hnQ (Nat.lt_of_not_ge h)

end

end OMA.R_oeis_a242248_R1
