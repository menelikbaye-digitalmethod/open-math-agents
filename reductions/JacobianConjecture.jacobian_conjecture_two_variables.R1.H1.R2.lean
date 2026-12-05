import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1
import Mathlib

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R2

open MvPolynomial RegularFunction

def H1 : Prop := ∀ {field : Type} [Field field] [CharZero field]
    (plane : RegularFunction field (Fin 2) (Fin 2)),
    (∃ scalar : field, scalar ≠ 0 ∧ plane.Jacobian.det = C scalar) → ∀ axis : Fin 2,
    ∃ numerator denominator : MvPolynomial (Fin 2) field,
      denominator ≠ 0 ∧
      bind₁ plane numerator = X axis * bind₁ plane denominator

def H2 : Prop := ∀ {field : Type} [Field field]
    (left right : MvPolynomial (Fin 2) field), IsRelPrime left right → ∀ axis : Fin 2,
    ∃ (equation : Polynomial field) (first second : MvPolynomial (Fin 2) field),
      equation ≠ 0 ∧ equation.eval₂ C (X axis) = first * left + second * right

variable {field : Type} [Field field]

private theorem fraction_coprime (left right : Polynomial (Polynomial field)) (reduced : IsRelPrime left right) :
    let embed := algebraMap (Polynomial field) (FractionRing (Polynomial field))
    IsCoprime (left.map embed) (right.map embed) := by
  intro embed
  induction left using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    rw [Polynomial.map_zero, isCoprime_zero_left]
    exact (isRelPrime_zero_left.mp reduced).map (Polynomial.mapRingHom embed)
  | unit term unit =>
    exact isRelPrime_iff_isCoprime.mp ((unit.map (Polynomial.mapRingHom embed)).isRelPrime_left)
  | mul term factor nonzero irreducible induction =>
    rw [Polynomial.map_mul]
    apply IsCoprime.mul_left _ (induction (reduced.of_dvd_left (dvd_mul_left _ _)))
    by_cases constant : factor.natDegree = 0
    · have form := Polynomial.eq_C_of_natDegree_eq_zero constant
      have coefficient : factor.coeff 0 ≠ 0 := fun zero => irreducible.ne_zero (by simpa [zero] using form)
      have survives : embed (factor.coeff 0) ≠ 0 := fun zero => coefficient
        ((IsFractionRing.injective (Polynomial field) (FractionRing (Polynomial field))) (zero.trans (map_zero _).symm))
      rw [form, Polynomial.map_C]
      exact isRelPrime_iff_isCoprime.mp (((isUnit_iff_ne_zero.mpr survives).map Polynomial.C).isRelPrime_left)
    · have primitive := irreducible.isPrimitive constant
      have mapped := (primitive.irreducible_iff_irreducible_map_fraction_map (K := FractionRing (Polynomial field))).mp irreducible
      apply mapped.coprime_iff_not_dvd.mpr
      intro divides
      exact irreducible.not_isUnit (reduced (dvd_mul_right _ _) (primitive.dvd_of_fraction_map_dvd_fraction_map divides))

private theorem bivariate_eliminant (left right : Polynomial (Polynomial field)) (reduced : IsRelPrime left right) :
    ∃ (equation : Polynomial field) (first second : Polynomial (Polynomial field)), equation ≠ 0 ∧
      Polynomial.C equation = first * left + second * right := by
  classical
  by_cases degrees : left.natDegree ≠ 0 ∨ right.natDegree ≠ 0
  · let embed := algebraMap (Polynomial field) (FractionRing (Polynomial field))
    have regular := Polynomial.resultant_ne_zero (left.map embed) (right.map embed) (fraction_coprime left right reduced)
    have embedding : Function.Injective embed := IsFractionRing.injective _ _
    have nonzero : left.resultant right left.natDegree right.natDegree ≠ 0 := by
      intro zero; apply regular
      rw [Polynomial.natDegree_map_eq_of_injective embedding, Polynomial.natDegree_map_eq_of_injective embedding,
        Polynomial.resultant_map_map, zero, map_zero]
    obtain ⟨first, second, _, _, identity⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant left right le_rfl le_rfl degrees
    exact ⟨_, first, second, nonzero, by simpa only [mul_comm] using identity.symm⟩
  · push Not at degrees
    by_cases empty : left = 0
    · subst left
      have value := Polynomial.eq_C_of_natDegree_eq_zero degrees.2
      refine ⟨_, 0, 1, ?_, by simpa using value.symm⟩
      intro zero; exact (isRelPrime_zero_left.mp reduced).ne_zero (by simpa [zero] using value)
    · have value := Polynomial.eq_C_of_natDegree_eq_zero degrees.1
      refine ⟨_, 1, 0, ?_, by simpa using value.symm⟩
      intro zero; exact empty (by simpa [zero] using value)

theorem elimination : H2 := by
  intro field _ left right reduced axis
  classical
  let coordinates := (renameEquiv field (Equiv.swap axis (1 : Fin 2))).trans
    ((finSuccEquiv field 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv field (Fin 1))))
  have constants (value : field) : coordinates (C value) = Polynomial.C (Polynomial.C value) := coordinates.commutes value
  have variable_image : coordinates (X axis) = Polynomial.C Polynomial.X := by
    change Polynomial.map (uniqueAlgEquiv field (Fin 1)).toRingHom
      (finSuccEquiv field 1 (rename (Equiv.swap axis (1 : Fin 2)) (X axis))) = _
    rw [rename_X, Equiv.swap_apply_left]
    change Polynomial.map _ (finSuccEquiv field 1 (X (0 : Fin 1).succ)) = _
    rw [finSuccEquiv_X_succ (R := field) (j := (0 : Fin 1)), Polynomial.map_C]
    change Polynomial.C (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) (X 0)) = _
    rw [MvPolynomial.eval₂_X]
  have specializes (equation : Polynomial field) : coordinates (equation.eval₂ C (X axis)) = Polynomial.C equation := by
    induction equation using Polynomial.induction_on' with
    | add first second hf hs => simp [hf, hs]
    | monomial degree coefficient =>
      rw [Polynomial.eval₂_monomial, map_mul, constants, map_pow, variable_image, ← Polynomial.C_mul_X_pow_eq_monomial]; simp
  have preserved : IsRelPrime (coordinates left) (coordinates right) := by
    intro divisor first second
    have divides_left := map_dvd coordinates.symm.toRingHom first
    have divides_right := map_dvd coordinates.symm.toRingHom second
    have unit : IsUnit (coordinates.symm divisor) := reduced (by simpa using divides_left) (by simpa using divides_right)
    simpa using unit.map coordinates.toRingHom
  obtain ⟨equation, first, second, nonzero, identity⟩ := bivariate_eliminant _ _ preserved
  refine ⟨equation, coordinates.symm first, coordinates.symm second, nonzero, coordinates.injective ?_⟩
  simpa only [specializes, map_add, map_mul, AlgEquiv.apply_symm_apply] using identity

theorem chain_rule (plane : RegularFunction field (Fin 2) (Fin 2)) (axis : Fin 2)
    (relation : MvPolynomial (Fin 2) field) :
    pderiv axis (bind₁ plane relation) = pderiv axis (plane 0) * bind₁ plane (pderiv 0 relation) +
      pderiv axis (plane 1) * bind₁ plane (pderiv 1 relation) := by
  induction relation using MvPolynomial.induction_on with
  | C value => simp
  | add left right hl hr => simp only [map_add, hl, hr]; ring
  | mul_X term index induction =>
    rw [map_mul, bind₁_X_right, pderiv_mul, induction, pderiv_mul, pderiv_mul]
    fin_cases index <;> simp <;> ring

private theorem deriv_degree (relation : MvPolynomial (Fin 2) field) (axis : Fin 2)
    (degree : ℕ) (bound : relation.totalDegree ≤ degree + 1) : (pderiv axis relation).totalDegree ≤ degree := by
  classical
  have weight (powers : Fin 2 →₀ ℕ) : powers.sum (fun _ value => value) = powers 0 + powers 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  apply Finset.sup_le
  intro powers member
  have nonzero := mem_support_iff.mp member
  rw [coeff_pderiv] at nonzero
  have source := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul nonzero))
  rw [weight] at source ⊢
  fin_cases axis <;> simp at source <;> omega

private theorem constant_of_partials [CharZero field] (relation : MvPolynomial (Fin 2) field)
    (vanish : ∀ axis, pderiv axis relation = 0) : relation = C (relation.coeff 0) := by
  classical
  ext powers
  by_cases zero : powers = 0
  · simp [zero]
  · obtain ⟨axis, present⟩ : ∃ axis, powers axis ≠ 0 := by
      by_contra! missing; exact zero (Finsupp.ext missing)
    let rest := powers - Finsupp.single axis 1
    have recover : rest + Finsupp.single axis 1 = powers := Finsupp.sub_add_single_one_cancel present
    have entry := coeff_pderiv (i := axis) relation rest
    rw [vanish, coeff_zero, recover] at entry
    have factor : (rest axis : field) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (rest axis)
    have coeff_zero' := (mul_eq_zero.mp entry.symm).resolve_right factor
    simp [coeff_C, Ne.symm zero, coeff_zero']

theorem substitution_injective [CharZero field] (plane : RegularFunction field (Fin 2) (Fin 2))
    (regular : plane.Jacobian.det ≠ 0) : Function.Injective (bind₁ plane) := by
  have partials (relation : MvPolynomial (Fin 2) field) (vanish : bind₁ plane relation = 0)
      (axis : Fin 2) : bind₁ plane (pderiv axis relation) = 0 := by
    have first := (chain_rule plane 0 relation).symm
    have second := (chain_rule plane 1 relation).symm
    rw [vanish, map_zero] at first second
    apply (mul_eq_zero.mp (show plane.Jacobian.det * bind₁ plane (pderiv axis relation) = 0 from ?_)).resolve_left regular
    simp only [RegularFunction.Jacobian, Matrix.det_fin_two, Matrix.of_apply]
    fin_cases axis
    · change _ * bind₁ plane (pderiv 0 relation) = 0
      linear_combination pderiv 1 (plane 1) * first - pderiv 0 (plane 1) * second
    · change _ * bind₁ plane (pderiv 1 relation) = 0
      linear_combination pderiv 0 (plane 0) * second - pderiv 1 (plane 0) * first
  have kernel (degree : ℕ) (relation : MvPolynomial (Fin 2) field)
      (bound : relation.totalDegree ≤ degree) (vanish : bind₁ plane relation = 0) : relation = 0 := by
    induction degree generalizing relation with
    | zero =>
      have constant := totalDegree_eq_zero_iff_eq_C.mp (by omega : relation.totalDegree = 0)
      calc
        relation = C (relation.coeff 0) := constant
        _ = bind₁ plane (C (relation.coeff 0)) := (bind₁_C_right plane _).symm
        _ = bind₁ plane relation := congrArg (bind₁ plane) constant.symm
        _ = 0 := vanish
    | succ degree induction =>
      have constant := constant_of_partials relation fun axis => induction _ (deriv_degree _ axis degree bound) (partials _ vanish axis)
      calc
        relation = C (relation.coeff 0) := constant
        _ = 0 := by rw [← bind₁_C_right plane, ← constant, vanish]
  intro left right same
  exact sub_eq_zero.mp (kernel (left - right).totalDegree _ le_rfl (by rw [map_sub, same, sub_self]))

private theorem univariate_chain (equation : Polynomial field) (value : MvPolynomial (Fin 2) field)
    (axis : Fin 2) : pderiv axis (equation.eval₂ C value) = equation.derivative.eval₂ C value * pderiv axis value := by
  induction equation using Polynomial.induction_on' with
  | add left right hl hr => simp [hl, hr, add_mul]
  | monomial degree coefficient =>
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, pderiv_C_mul, pderiv_pow, map_mul, map_natCast]; ring

theorem common_factor_divides_jacobian (prime left right : MvPolynomial (Fin 2) field)
    (first : prime ∣ left) (second : prime ∣ right) :
    prime ∣ pderiv 0 left * pderiv 1 right - pderiv 0 right * pderiv 1 left := by
  obtain ⟨firstQuotient, rfl⟩ := first
  obtain ⟨secondQuotient, rfl⟩ := second
  refine ⟨pderiv 0 prime * firstQuotient * pderiv 1 secondQuotient +
    pderiv 0 firstQuotient * pderiv 1 prime * secondQuotient + prime * pderiv 0 firstQuotient * pderiv 1 secondQuotient -
    pderiv 0 prime * secondQuotient * pderiv 1 firstQuotient - pderiv 0 secondQuotient * pderiv 1 prime * firstQuotient -
    prime * pderiv 0 secondQuotient * pderiv 1 firstQuotient, ?_⟩
  simp only [pderiv_mul]; ring

theorem no_contracted_curve (plane : RegularFunction field (Fin 2) (Fin 2)) (regular : IsUnit plane.Jacobian.det)
    (first second : Polynomial field) (hs : first.Separable) (ht : second.Separable)
    (factor : MvPolynomial (Fin 2) field) (prime : Prime factor)
    (hl : factor ∣ first.eval₂ C (plane 0)) (hr : factor ∣ second.eval₂ C (plane 1)) : False := by
  have excludes (equation : Polynomial field) (separable : equation.Separable) (value : MvPolynomial (Fin 2) field)
      (divides : factor ∣ equation.eval₂ C value) : ¬ factor ∣ equation.derivative.eval₂ C value := by
    intro other
    have pair := (show IsCoprime equation equation.derivative from separable).map (Polynomial.eval₂RingHom C value)
    exact prime.not_isUnit (pair.isRelPrime divides other)
  have divides := common_factor_divides_jacobian factor _ _ hl hr
  have identity : pderiv 0 (first.eval₂ C (plane 0)) * pderiv 1 (second.eval₂ C (plane 1)) -
      pderiv 0 (second.eval₂ C (plane 1)) * pderiv 1 (first.eval₂ C (plane 0)) =
      (first.derivative.eval₂ C (plane 0) * second.derivative.eval₂ C (plane 1)) * plane.Jacobian.det := by
    simp only [univariate_chain, RegularFunction.Jacobian, Matrix.det_fin_two, Matrix.of_apply]; ring
  rw [identity] at divides
  rcases prime.dvd_or_dvd divides with product | determinant
  · exact (prime.dvd_or_dvd product).elim (excludes first hs _ hl) (excludes second ht _ hr)
  · exact prime.not_isUnit (isUnit_of_dvd_unit determinant regular)

private theorem separable_factor [CharZero field] (factor value : MvPolynomial (Fin 2) field) (prime : Prime factor)
    (equation : Polynomial field) (nonzero : equation ≠ 0) (divides : factor ∣ equation.eval₂ C value) :
    ∃ simple : Polynomial field, simple.Separable ∧ factor ∣ simple.eval₂ C value := by
  induction equation using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (nonzero rfl).elim
  | unit term unit => exact (prime.not_isUnit (isUnit_of_dvd_unit divides (unit.map (Polynomial.eval₂RingHom C value)))).elim
  | mul term atom hterm irreducible induction =>
    rw [Polynomial.eval₂_mul] at divides
    rcases prime.dvd_or_dvd divides with hit | rest
    · exact ⟨atom, irreducible.separable, hit⟩
    · exact induction hterm rest

private theorem reduced_fraction (plane : RegularFunction field (Fin 2) (Fin 2))
    (injective : Function.Injective (bind₁ plane)) (axis : Fin 2) (top bottom : MvPolynomial (Fin 2) field)
    (proper : bottom ≠ 0) (equation : bind₁ plane top = X axis * bind₁ plane bottom) :
    ∃ numerator denominator : MvPolynomial (Fin 2) field, denominator ≠ 0 ∧ IsRelPrime numerator denominator ∧
      bind₁ plane numerator = X axis * bind₁ plane denominator := by
  let : GCDMonoid (MvPolynomial (Fin 2) field) := UniqueFactorizationMonoid.toGCDMonoid _
  obtain ⟨numerator, denominator, first, second, relativelyPrime⟩ := extract_gcd top bottom
  have common : gcd top bottom ≠ 0 := fun zero => proper (second.trans (by rw [zero, zero_mul]))
  have nonzero : bind₁ plane (gcd top bottom) ≠ 0 := fun zero => common (injective (zero.trans (map_zero _).symm))
  refine ⟨numerator, denominator, fun zero => proper (second.trans (by rw [zero, mul_zero])), gcd_isUnit_iff_isRelPrime.mp relativelyPrime, mul_left_cancel₀ nonzero ?_⟩
  calc
    _ = bind₁ plane top := (map_mul _ _ _).symm.trans (congrArg (bind₁ plane) first.symm)
    _ = X axis * bind₁ plane bottom := equation
    _ = X axis * (bind₁ plane (gcd top bottom) * bind₁ plane denominator) :=
      congrArg (X axis * ·) ((congrArg (bind₁ plane) second).trans (map_mul _ _ _))
    _ = _ := by ring

private theorem inverse_from_elimination [CharZero field] (eliminate : H2) (plane : RegularFunction field (Fin 2) (Fin 2))
    (nondegenerate : ∃ scalar : field, scalar ≠ 0 ∧ plane.Jacobian.det = C scalar)
    (rational : ∀ axis : Fin 2, ∃ top bottom : MvPolynomial (Fin 2) field,
      bottom ≠ 0 ∧ bind₁ plane top = X axis * bind₁ plane bottom) :
    ∃ inverse : RegularFunction field (Fin 2) (Fin 2), inverse.comp plane = RegularFunction.id field (Fin 2) ∧
      plane.comp inverse = RegularFunction.id field (Fin 2) := by
  obtain ⟨scalar, nonzero, determinant⟩ := nondegenerate
  have unit : IsUnit plane.Jacobian.det := determinant ▸ (isUnit_iff_ne_zero.mpr nonzero).map C
  have injective := substitution_injective plane unit.ne_zero
  have preimage (axis : Fin 2) : ∃ expression, bind₁ plane expression = X axis := by
    obtain ⟨top, bottom, hp, eqn⟩ := rational axis
    obtain ⟨numerator, denominator, proper, reduced, fraction⟩ := reduced_fraction plane injective axis top bottom hp eqn
    have survives : bind₁ plane denominator ≠ 0 := fun zero => proper (injective (zero.trans (map_zero _).symm))
    have invertible : IsUnit (bind₁ plane denominator) := by
      by_contra nonunit
      obtain ⟨factor, irreducible, hd⟩ := WfDvdMonoid.exists_irreducible_factor nonunit survives
      have prime := irreducible.prime
      have hn : factor ∣ bind₁ plane numerator := fraction ▸ hd.trans (dvd_mul_left _ _)
      have specialization (index : Fin 2) : ∃ equation : Polynomial field,
          equation.Separable ∧ factor ∣ equation.eval₂ C (plane index) := by
        obtain ⟨equation, first, second, nonzeroEquation, identity⟩ := eliminate numerator denominator reduced index
        apply separable_factor factor (plane index) prime equation nonzeroEquation
        have specialize : bind₁ plane (equation.eval₂ C (X index)) = equation.eval₂ C (plane index) := by
          have fixes : (bind₁ plane).toRingHom.comp C = C := RingHom.ext (bind₁_C_right plane)
          calc
            _ = equation.eval₂ ((bind₁ plane).toRingHom.comp C) ((bind₁ plane).toRingHom (X index)) :=
              Polynomial.hom_eval₂ equation C (bind₁ plane).toRingHom (X index)
            _ = _ := by rw [fixes]; exact congrArg (fun value => equation.eval₂ C value) (bind₁_X_right plane index)
        have evaluated := congrArg (bind₁ plane) identity
        rw [specialize, map_add, map_mul, map_mul] at evaluated
        rw [evaluated]; exact dvd_add (hn.trans (dvd_mul_left _ _)) (hd.trans (dvd_mul_left _ _))
      obtain ⟨first, hs, hl⟩ := specialization 0
      obtain ⟨second, ht, hr⟩ := specialization 1
      exact no_contracted_curve plane unit first second hs ht factor prime hl hr
    obtain ⟨value, hu, constant⟩ := isUnit_iff_eq_C_of_isReduced.mp invertible
    refine ⟨numerator * C value⁻¹, ?_⟩
    rw [map_mul, bind₁_C_right, fraction, constant, mul_assoc, ← map_mul, mul_inv_cancel₀ hu.ne_zero, map_one, mul_one]
  choose inverse left using preimage
  have one_side : plane.comp inverse = RegularFunction.id field (Fin 2) := funext left
  refine ⟨inverse, ?_, one_side⟩
  funext axis; apply injective
  change bind₁ plane (bind₁ inverse (plane axis)) = bind₁ plane (X axis)
  rw [bind₁_bind₁, show (fun index => bind₁ plane (inverse index)) = X from one_side, bind₁_X_left, AlgHom.id_apply, bind₁_X_right]

theorem birational_inverse_iff [CharZero field] (plane : RegularFunction field (Fin 2) (Fin 2))
    (regular : ∃ scalar : field, scalar ≠ 0 ∧ plane.Jacobian.det = C scalar) :
    (∀ axis : Fin 2, ∃ top bottom : MvPolynomial (Fin 2) field, bottom ≠ 0 ∧
      bind₁ plane top = X axis * bind₁ plane bottom) ↔
    ∃ inverse : RegularFunction field (Fin 2) (Fin 2), inverse.comp plane = RegularFunction.id field (Fin 2) ∧
      plane.comp inverse = RegularFunction.id field (Fin 2) := by
  constructor
  · exact inverse_from_elimination elimination plane regular
  · rintro ⟨inverse, _, side⟩ axis
    exact ⟨inverse axis, 1, one_ne_zero, by simpa [RegularFunction.comp, RegularFunction.id] using congrFun side axis⟩

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1.H1 := by
  intro rational eliminate field _ _ plane regular
  exact inverse_from_elimination eliminate plane regular (rational plane regular)

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R2
