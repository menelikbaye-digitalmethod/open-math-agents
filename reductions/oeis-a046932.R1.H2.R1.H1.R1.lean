import OMAReductions.R_oeis_a046932_R1_H2_R1

namespace OMA.R_oeis_a046932_R1_H2_R1_H1_R1

open Polynomial OMA.S_oeis_a046932
open scoped Polynomial

def H1 : Prop := ∀ index prime : ℕ, 3 ≤ index → prime.Prime →
    let expected := 2 ^ a index - 1
    prime ^ 2 ∣ expected →
    (∀ depth : ℕ, 0 < depth → depth < a index → ¬ expected / prime ∣ 2 ^ depth - 1) →
    ¬ (X ^ (2 ^ index - 1) + X + 1 : (ZMod 2)[X]) ∣ X ^ (expected / prime) + 1

def H2 : Prop := ∀ index prime : ℕ, 3 ≤ index → prime.Prime →
    let expected := 2 ^ a index - 1
    prime ∣ expected → ¬ prime ^ 2 ∣ expected →
    (∀ depth : ℕ, 0 < depth → depth < a index → ¬ expected / prime ∣ 2 ^ depth - 1) →
    ¬ (X ^ (2 ^ index - 1) + X + 1 : (ZMod 2)[X]) ∣ X ^ (expected / prime) + 1

theorem linearization_reflects_dvd (divisor dividend : (ZMod 2)[X]) (nonconstant : divisor.natDegree ≠ 0) :
    let lift : (ZMod 2)[X] → (ZMod 2)[X] := fun word => word.sum (fun index digit => monomial (2 ^ index) digit)
    lift divisor ∣ lift dividend ↔ divisor ∣ dividend := by
  intro lift
  have additive (left right : (ZMod 2)[X]) : lift (left + right) = lift left + lift right := by
    exact sum_add_index _ _ _ (fun index => by simp) (fun index left right => by simp)
  have atom (index : ℕ) (digit : ZMod 2) : lift (monomial index digit) = monomial (2 ^ index) digit := by
    exact sum_monomial_index _ _ (by simp)
  have lift_zero : lift 0 = 0 := by dsimp [lift]; simp
  have shift (word : (ZMod 2)[X]) : lift (X * word) = (lift word) ^ 2 := by
    induction word using Polynomial.induction_on' with
    | add left right ih_left ih_right =>
      rw [mul_add, additive, additive, ih_left, ih_right, add_pow_char (lift left) (lift right) 2]
    | monomial index digit =>
      rw [← monomial_one_one_eq_X, monomial_mul_monomial, one_mul, atom, atom, monomial_pow]
      have fixed : digit ^ 2 = digit := (show ∀ entry : ZMod 2, entry ^ 2 = entry by decide) digit
      rw [fixed, Nat.add_comm 1 index, pow_succ]
  have multiples (factor word : (ZMod 2)[X]) : lift word ∣ lift (factor * word) := by
    have monic_shift (index : ℕ) : lift word ∣ lift (X ^ index * word) := by
      induction index with
      | zero => simp
      | succ index induction =>
        rw [pow_succ', mul_assoc, shift]; exact induction.trans (dvd_pow_self _ (by decide))
    induction factor using Polynomial.induction_on' with
    | add left right ih_left ih_right => rw [add_mul, additive]; exact dvd_add ih_left ih_right
    | monomial index digit =>
      have cases : digit = 0 ∨ digit = 1 := (show ∀ entry : ZMod 2, entry = 0 ∨ entry = 1 by decide) digit
      rcases cases with rfl | rfl
      · simp [lift_zero]
      · simpa only [monomial_one_right_eq_X_pow] using monic_shift index
  have coefficient (word : (ZMod 2)[X]) (index : ℕ) : (lift word).coeff (2 ^ index) = word.coeff index := by
    induction word using Polynomial.induction_on' with
    | add left right ih_left ih_right => rw [additive, coeff_add, coeff_add, ih_left, ih_right]
    | monomial position digit =>
      rw [atom, coeff_monomial, coeff_monomial]
      by_cases same : position = index
      · simp [same]
      · have different : (2 : ℕ) ^ position ≠ 2 ^ index := fun eq =>
          same ((Nat.pow_right_injective (by decide : 2 ≤ 2)) eq)
        simp [same, different]
  have degree (word : (ZMod 2)[X]) (nonzero : word ≠ 0) : (lift word).natDegree = 2 ^ word.natDegree := by
    apply Nat.le_antisymm
    · change (word.sum (fun index digit => monomial (2 ^ index) digit) : (ZMod 2)[X]).natDegree ≤ _
      rw [sum_def]; apply natDegree_sum_le_of_forall_le
      intro index member
      exact (natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by decide) (le_natDegree_of_mem_supp _ member))
    · apply le_natDegree_of_ne_zero
      rw [coefficient]; exact mt leadingCoeff_eq_zero.mp nonzero
  constructor
  · intro divides
    by_contra fails
    have rest : dividend % divisor ≠ 0 := fun zero => fails ⟨dividend / divisor,
      by simpa only [zero, zero_add] using (EuclideanDomain.mod_add_div dividend divisor).symm⟩
    have decomposition := congrArg lift (EuclideanDomain.mod_add_div' dividend divisor)
    rw [additive] at decomposition
    have divides_rest : lift divisor ∣ lift (dividend % divisor) := by
      have both := dvd_sub divides (multiples (dividend / divisor) divisor)
      rwa [← decomposition, add_sub_cancel_right] at both
    have nonzero_lift : lift (dividend % divisor) ≠ 0 := by
      intro zero
      apply rest; ext index
      rw [← coefficient, zero]; simp
    have order := natDegree_le_of_dvd divides_rest nonzero_lift
    have divisor_ne : divisor ≠ 0 := by rintro rfl; simp at nonconstant
    rw [degree divisor divisor_ne, degree _ rest] at order
    exact (Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (natDegree_mod_lt dividend nonconstant))) order
  · rintro ⟨factor, rfl⟩; rw [mul_comm]; exact multiples _ _

private theorem trinomial_degree (index : ℕ) (large : 2 ≤ index) :
    (X ^ index + X + 1 : (ZMod 2)[X]).natDegree = index := by
  have linear : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ZMod 2)
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [linear, natDegree_X_pow]; omega

theorem frobenius_transfer (index depth : ℕ) (large : 2 ≤ index) :
    ((X ^ (2 ^ index - 1) + X + 1 : (ZMod 2)[X]) ∣ X ^ (2 ^ depth - 1) + 1) ↔
      ((X ^ index + X + 1 : (ZMod 2)[X]) ∣ X ^ depth + 1) := by
  let lift : (ZMod 2)[X] → (ZMod 2)[X] := fun word => word.sum (fun place digit => monomial (2 ^ place) digit)
  have additive (left right : (ZMod 2)[X]) : lift (left + right) = lift left + lift right :=
    sum_add_index _ _ _ (fun place => by simp) (fun place left right => by simp)
  have power_image (place : ℕ) : lift (X ^ place) = X ^ (2 ^ place) := by
    rw [← monomial_one_right_eq_X_pow, ← monomial_one_right_eq_X_pow]
    exact sum_monomial_index _ _ (by simp)
  have one_image : lift 1 = X := by simpa using power_image 0
  have variable_image : lift X = X ^ 2 := by simpa using power_image 1
  have raise (place : ℕ) : (X : (ZMod 2)[X]) * X ^ (2 ^ place - 1) = X ^ (2 ^ place) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
  have left_image : lift (X ^ index + X + 1) = X * (X ^ (2 ^ index - 1) + X + 1) := by
    rw [additive, additive, power_image, variable_image, one_image, mul_add, mul_add, raise]; ring
  have right_image : lift (X ^ depth + 1) = X * (X ^ (2 ^ depth - 1) + 1) := by
    rw [additive, power_image, one_image, mul_add, raise, mul_one]
  have result := linearization_reflects_dvd (X ^ index + X + 1) (X ^ depth + 1)
    (by rw [trinomial_degree index large]; omega)
  change lift (X ^ index + X + 1) ∣ lift (X ^ depth + 1) ↔ _ at result
  rw [left_image, right_image, mul_dvd_mul_iff_left (X_ne_zero : (X : (ZMod 2)[X]) ≠ 0)] at result
  exact result

private theorem plus_one_iff {algebra : Type*} [CommRing algebra] [Algebra (ZMod 2) algebra]
    (value : algebra) : value + 1 = 0 ↔ value = 1 := by
  have zero : (2 : algebra) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) algebra) (show (2 : ZMod 2) = 0 by decide)
  constructor
  · intro sum; linear_combination sum - zero
  · rintro rfl; linear_combination zero

private theorem root_test (index depth : ℕ) : (X ^ index + X + 1 : (ZMod 2)[X]) ∣ X ^ depth + 1 ↔
    AdjoinRoot.root (X ^ index + X + 1 : (ZMod 2)[X]) ^ depth = 1 := by
  rw [← AdjoinRoot.mk_eq_zero]
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one, plus_one_iff]

private theorem period_order (index : ℕ) : a index = orderOf (AdjoinRoot.root (X ^ index + X + 1 : (ZMod 2)[X])) := by
  classical
  let root := AdjoinRoot.root (X ^ index + X + 1 : (ZMod 2)[X])
  unfold a; simp_rw [root_test, ← orderOf_dvd_iff_pow_eq_one]
  change sInf {depth : ℕ | 0 < depth ∧ orderOf root ∣ depth} = orderOf root
  by_cases zero : orderOf root = 0
  · have empty : {depth : ℕ | 0 < depth ∧ orderOf root ∣ depth} = ∅ := by
      ext depth; simp [zero]; omega
    rw [empty, Nat.sInf_empty, zero]
  · have member : orderOf root ∈ {depth : ℕ | 0 < depth ∧ orderOf root ∣ depth} :=
      ⟨Nat.pos_of_ne_zero zero, dvd_refl _⟩
    have least := Nat.sInf_mem ⟨_, member⟩
    exact le_antisymm (Nat.sInf_le member) (Nat.le_of_dvd least.1 least.2)

private theorem period_test (index depth : ℕ) : (X ^ index + X + 1 : (ZMod 2)[X]) ∣ X ^ depth + 1 ↔
    a index ∣ depth := by rw [root_test, period_order, orderOf_dvd_iff_pow_eq_one]

theorem divides_mersenne_iff (index depth : ℕ) (large : 2 ≤ index) :
    a (2 ^ index - 1) ∣ 2 ^ depth - 1 ↔ a index ∣ depth := by
  rw [← period_test, ← period_test]; exact frobenius_transfer index depth large

theorem positive_period (index : ℕ) (large : 2 ≤ index) : 0 < a index := by
  classical
  let trinomial : (ZMod 2)[X] := X ^ index + X + 1
  let root := AdjoinRoot.root trinomial
  have nonzero : trinomial ≠ 0 := by
    intro zero; have deg := trinomial_degree index large
    change trinomial.natDegree = index at deg; rw [zero, natDegree_zero] at deg; omega
  let basis := (AdjoinRoot.powerBasisAux nonzero).equivFun
  let : Finite (AdjoinRoot trinomial) := Finite.of_injective basis basis.injective
  have equation : root ^ index + root + 1 = 0 := by
    calc
      _ = AdjoinRoot.mk trinomial (X ^ index + X + 1) := by simp [root]
      _ = 0 := AdjoinRoot.mk_self
  have inverse : root * (root ^ (index - 1) + 1) = 1 := by
    rw [mul_add, ← pow_succ', Nat.sub_add_cancel (by omega), mul_one]
    exact (plus_one_iff _).mp equation
  obtain ⟨unit, represents⟩ := isUnit_iff_exists_inv.mpr ⟨_, inverse⟩
  rw [period_order]; change 0 < orderOf root
  rw [← represents, orderOf_units]; exact orderOf_pos unit

theorem mersenne_prime_case (index : ℕ) (large : 2 ≤ index) (prime : (2 ^ a index - 1).Prime) :
    a (2 ^ index - 1) = 2 ^ a index - 1 := by
  have upper := (divides_mersenne_iff index (a index) large).mpr (dvd_refl _)
  rcases (Nat.dvd_prime prime).mp upper with trivial | result
  · have unit : a (2 ^ index - 1) ∣ 2 ^ 1 - 1 := by rw [trivial]; decide
    have period_one := (Nat.dvd_one.mp ((divides_mersenne_iff index 1 large).mp unit))
    rw [period_one] at prime; norm_num at prime
  · exact result

theorem main : H1 → H2 → OMA.R_oeis_a046932_R1_H2_R1.H1 := by
  intro repeated simple index large
  let period := a (2 ^ index - 1)
  let expected := 2 ^ a index - 1
  have positive : 0 < expected := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (positive_period index (by omega)).ne')
  have upper : period ∣ expected := (divides_mersenne_iff index (a index) (by omega)).mpr (dvd_refl _)
  change expected ∣ period
  by_contra wrong
  obtain ⟨ratio, product⟩ := upper
  have ratio_ne : ratio ≠ 1 := by rintro rfl; simp_all
  obtain ⟨prime, primality, divides⟩ := Nat.exists_prime_and_dvd ratio_ne
  obtain ⟨factor, factorization⟩ := divides
  have exact_product : expected = prime * (period * factor) := by rw [product, factorization]; ring
  have prime_divides : prime ∣ expected := ⟨_, exact_product⟩
  have period_divides : period ∣ expected / prime := by
    rw [exact_product, Nat.mul_div_cancel_left _ primality.pos]; exact dvd_mul_right _ _
  have survives (depth : ℕ) (pos : 0 < depth) (less : depth < a index) : ¬ expected / prime ∣ 2 ^ depth - 1 := by
    intro hit
    have contradiction := (divides_mersenne_iff index depth (by omega)).mp (period_divides.trans hit)
    exact (Nat.not_le_of_gt less) (Nat.le_of_dvd pos contradiction)
  have exists_period := (period_test (2 ^ index - 1) (expected / prime)).mpr period_divides
  by_cases square : prime ^ 2 ∣ expected
  · exact repeated index prime large primality square survives exists_period
  · exact simple index prime large primality prime_divides square survives exists_period

theorem hypotheses_iff : (H1 ∧ H2) ↔ OMA.R_oeis_a046932_R1_H2_R1.H1 := by
  constructor
  · rintro ⟨repeated, simple⟩; exact main repeated simple
  · intro all_cases
    have exclude (index prime : ℕ) (large : 3 ≤ index) (primality : prime.Prime)
        (divides : prime ∣ 2 ^ a index - 1) :
        ¬ (X ^ (2 ^ index - 1) + X + 1 : (ZMod 2)[X]) ∣ X ^ ((2 ^ a index - 1) / prime) + 1 := by
      intro test
      let expected := 2 ^ a index - 1
      have pos : 0 < expected := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (positive_period index (by omega)).ne')
      have divisibility : expected ∣ expected / prime := (all_cases index large).trans ((period_test _ _).mp test)
      exact (Nat.not_le_of_gt (Nat.div_lt_self pos primality.one_lt))
        (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd pos divides) primality.pos) divisibility)
    constructor
    · intro index prime large primality expected square test
      exact exclude index prime large primality ((dvd_pow_self prime (by decide : 2 ≠ 0)).trans square)
    · intro index prime large primality expected divides single test
      exact exclude index prime large primality divides

end OMA.R_oeis_a046932_R1_H2_R1_H1_R1
