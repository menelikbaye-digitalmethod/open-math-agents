import OMAStatements.S_mo_232844
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_mo_232844

open Polynomial WeierstrassCurve

private theorem j_congr {F : Type*} [Field F] {E E' : WeierstrassCurve F}
    [E.IsElliptic] [E'.IsElliptic] (h : E = E') : E.j = E'.j := by
  subst E'
  rfl

/-- A given Vélu quotient preserves the j-invariant exactly when it admits
a pointed isomorphism back to the original curve over the algebraic closure. -/
theorem veluPreservesJ_iff_variableChange {F : Type*} [Field F] [IsAlgClosed F]
    {E : WeierstrassCurve F} [E.IsElliptic] {ℓ : ℕ} (H : CyclicKernel E ℓ) :
    VeluPreservesJ H ↔ ∃ C : VariableChange F, C • veluQuotient H = E := by
  constructor
  · rintro ⟨hEll, hj⟩
    exact exists_variableChange_of_j_eq _ _ hj
  · rintro ⟨C, hC⟩
    have hΔ : (veluQuotient H).Δ ≠ 0 := by
      intro h
      have he : (C • veluQuotient H).Δ = 0 := by
        rw [variableChange_Δ, h, mul_zero]
      rw [hC] at he
      exact E.isUnit_Δ.ne_zero he
    have hEll : (veluQuotient H).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
    exact ⟨hEll, (variableChange_j (veluQuotient H) C).symm.trans (j_congr hC)⟩

/-- At any fixed elliptic curve and degree, the two geometric existence questions agree. -/
theorem primeDegreeEndomorphism_iff_veluPreservesJ {F : Type*} [Field F] [IsAlgClosed F]
    (E : WeierstrassCurve F) [E.IsElliptic] (ℓ : ℕ) :
    HasPrimeDegreeEndomorphism E ℓ ↔ ∃ H : CyclicKernel E ℓ, VeluPreservesJ H :=
  exists_congr (fun H => (veluPreservesJ_iff_variableChange H).symm)

private def shortModel {F : Type*} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, a, b⟩

private theorem shortModel_Δ {F : Type*} [Field F] (a b : F) :
    (shortModel a b).Δ = -64 * a ^ 3 - 432 * b ^ 2 := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, shortModel]
  ring

private theorem shortModel_c₄ {F : Type*} [Field F] (a b : F) :
    (shortModel a b).c₄ = -48 * a := by
  simp only [c₄, b₂, b₄, shortModel]
  ring

private theorem shortModel_baseChange {F L : Type*} [Field F] [Field L] [Algebra F L] (a b : F) :
    (shortModel a b).baseChange L = shortModel (algebraMap F L a) (algebraMap F L b) := by
  ext <;> simp [shortModel, baseChange, WeierstrassCurve.map]

private theorem natCast_ne_zero_char11 {F : Type*} [Field F] [CharP F 11]
    (n : ℕ) (h : ¬11 ∣ n) : (n : F) ≠ 0 :=
  (CharP.cast_eq_zero_iff F 11 n).not.mpr h

private theorem zeroModel_supersingular {F : Type*} [Field F] :
    Supersingular 11 (shortModel (0 : F) 1) := by
  have coeffZero (a b : F) : ((C a * X ^ 3 + C b) ^ 5).coeff 10 = 0 := by
    have hexpand :
        (C a * X ^ 3 + C b) ^ 5 =
          C a ^ 5 * X ^ 15 + 5 * C a ^ 4 * C b * X ^ 12 +
          10 * C a ^ 3 * C b ^ 2 * X ^ 9 + 10 * C a ^ 2 * C b ^ 3 * X ^ 6 +
          5 * C a * C b ^ 4 * X ^ 3 + C b ^ 5 := by ring
    rw [hexpand]
    simp only [← map_ofNat C, ← map_pow, ← map_mul, coeff_add, coeff_C_mul,
      coeff_X_pow, coeff_C]
    norm_num
  rw [Supersingular, if_neg (by decide : 11 ≠ 2)]
  have hpoly : (4 : Polynomial F) * X ^ 3 + C (shortModel (0 : F) 1).b₂ * X ^ 2 +
      C (2 * (shortModel (0 : F) 1).b₄) * X + C (shortModel (0 : F) 1).b₆ =
      C (4 : F) * X ^ 3 + C (4 : F) := by
    simp only [shortModel, b₂, b₄, b₆, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, mul_one, add_zero, zero_add, C_0, C_ofNat]
  rw [hpoly]
  exact coeffZero 4 4

private theorem specialModel_supersingular {F : Type*} [Field F] :
    Supersingular 11 (shortModel (1 : F) 0) := by
  have coeffZero (a b : F) : ((C a * X ^ 3 + C b * X) ^ 5).coeff 10 = 0 := by
    have hexpand :
        (C a * X ^ 3 + C b * X) ^ 5 =
          C a ^ 5 * X ^ 15 + 5 * C a ^ 4 * C b * X ^ 13 +
          10 * C a ^ 3 * C b ^ 2 * X ^ 11 + 10 * C a ^ 2 * C b ^ 3 * X ^ 9 +
          5 * C a * C b ^ 4 * X ^ 7 + C b ^ 5 * X ^ 5 := by ring
    rw [hexpand]
    simp only [← map_ofNat C, ← map_pow, ← map_mul, coeff_add, coeff_C_mul, coeff_X_pow]
    norm_num
  rw [Supersingular, if_neg (by decide : 11 ≠ 2)]
  have hpoly : (4 : Polynomial F) * X ^ 3 + C (shortModel (1 : F) 0).b₂ * X ^ 2 +
      C (2 * (shortModel (1 : F) 0).b₄) * X + C (shortModel (1 : F) 0).b₆ =
      C (4 : F) * X ^ 3 + C (4 : F) * X := by
    simp only [shortModel, b₂, b₄, b₆, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_mul, mul_one, add_zero, C_0, C_ofNat]
    norm_num [C_ofNat]
  rw [hpoly]
  exact coeffZero 4 4

open Classical in
private theorem twoKernel_points {F : Type*} [Field F] {E : WeierstrassCurve F}
    (H : CyclicKernel E 2) :
    ∃ P : E.toAffine.Point, P ≠ 0 ∧ -P = P ∧ H.points = {P} := by
  obtain ⟨P, hP, hUnique⟩ := (Nat.card_eq_two_iff' (0 : H.subgroup)).mp H.card
  have hP0 : (P : E.toAffine.Point) ≠ 0 := fun h => hP (Subtype.ext h)
  have hNeg : -P = P := hUnique (-P) (neg_ne_zero.mpr hP)
  refine ⟨P, hP0, congrArg (fun Q : H.subgroup => (Q : E.toAffine.Point)) hNeg, ?_⟩
  ext Q
  simp only [CyclicKernel.points, Finset.mem_erase, Set.Finite.mem_toFinset, SetLike.mem_coe,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hmem⟩
    exact congrArg (fun Q : H.subgroup => (Q : E.toAffine.Point))
      (hUnique ⟨Q, hmem⟩ (fun h => hne (congrArg Subtype.val h)))
  · intro h
    subst Q
    exact ⟨hP0, P.property⟩

open Classical in
private theorem veluQuotient_singleton {F : Type*} [Field F] {a b x : F}
    {h : (shortModel a b).toAffine.Nonsingular x 0}
    {H : CyclicKernel (shortModel a b) 2}
    (hpoints : H.points = {Affine.Point.some x 0 h}) :
    veluQuotient H = shortModel (a - 5 * (3 * x ^ 2 + a)) (b - 7 * (x * (3 * x ^ 2 + a))) := by
  unfold veluQuotient
  dsimp only
  rw [hpoints]
  simp only [@Finset.image_singleton, Finset.sum_singleton, pointCoordinates]
  ext <;> simp [shortModel, b₂]

private theorem nonzero_x_of_orderTwo_on_zeroModel {F : Type*} [Field F] [CharP F 11]
    {x y : F} (h : (shortModel (0 : F) 1).toAffine.Nonsingular x y)
    (hNeg : -Affine.Point.some x y h = Affine.Point.some x y h) : y = 0 ∧ x ≠ 0 := by
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at hNeg
  have hY : -y = y := by simpa [Affine.negY, shortModel] using hNeg.2
  have htwo : (2 : F) ≠ 0 := natCast_ne_zero_char11 2 (by decide)
  have hy : y = 0 := by
    have hmul : (2 : F) * y = 0 := by
      calc
        (2 : F) * y = -y + y := by rw [hY, two_mul]
        _ = 0 := neg_add_cancel y
    exact (mul_eq_zero.mp hmul).resolve_left htwo
  refine ⟨hy, ?_⟩
  intro hx
  have he := (Affine.equation_iff x y).mp h.1
  simp [shortModel, hx, hy] at he

private theorem zeroModel_no_velu_preservesJ {F : Type*} [Field F] [CharP F 11]
    [(shortModel (0 : F) 1).IsElliptic] (H : CyclicKernel (shortModel (0 : F) 1) 2) :
    ¬ VeluPreservesJ H := by
  obtain ⟨P, hP, hNeg, hpoints⟩ := twoKernel_points H
  cases P with
  | zero => exact False.elim (hP rfl)
  | some x y h =>
    obtain ⟨rfl, hx⟩ := nonzero_x_of_orderTwo_on_zeroModel h hNeg
    have hc₄ : (veluQuotient H).c₄ = (48 * 5 * 3 : F) * x ^ 2 := by
      rw [veluQuotient_singleton hpoints, shortModel_c₄]
      ring
    have hne : (veluQuotient H).c₄ ≠ 0 := by
      rw [hc₄]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (natCast_ne_zero_char11 48 (by decide))
          (natCast_ne_zero_char11 5 (by decide))) (natCast_ne_zero_char11 3 (by decide)))
        (pow_ne_zero _ hx)
    rintro ⟨hEll, hj⟩
    apply hne
    apply (j_eq_zero_iff (W := veluQuotient H)).mp
    exact hj.trans (j_eq_zero (W := shortModel 0 1) (by rw [shortModel_c₄, mul_zero]))

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev Field121 := GaloisField 11 2

private noncomputable abbrev zeroModel : WeierstrassCurve Field121 := shortModel 0 1

private instance {F : Type*} [Field F] [CharP F 11] :
    (shortModel (0 : F) 1).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [shortModel_Δ]
  simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_sub, one_pow, mul_one, neg_ne_zero]
  exact natCast_ne_zero_char11 432 (by decide)

private theorem geometric_zeroModel_eq :
    geometricCurve zeroModel =
      shortModel (0 : AlgebraicClosure Field121) 1 := by
  change (shortModel (0 : Field121) 1).baseChange _ = _
  rw [shortModel_baseChange, map_zero, map_one]

/-- In characteristic 11 the square-field model (y^2=x^3+1) has no degree-two
geometric endomorphism. -/
theorem no_degree_two_endomorphism :
    ¬ HasPrimeDegreeEndomorphism (geometricCurve zeroModel) 2 := by
  rw [geometric_zeroModel_eq]
  intro h
  obtain ⟨H, hj⟩ := (primeDegreeEndomorphism_iff_veluPreservesJ _ _).mp h
  exact zeroModel_no_velu_preservesJ H hj

open Classical in
private noncomputable def kernelOfOrderTwo {F : Type*} [Field F] {E : WeierstrassCurve F}
    (P : E.toAffine.Point) (hP : P ≠ 0) (hNeg : -P = P) : CyclicKernel E 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hTwo : (2 : ℕ) • P = 0 := calc
    (2 : ℕ) • P = -P + P := by rw [hNeg, two_nsmul]
    _ = 0 := neg_add_cancel P
  have hOrder : addOrderOf P = 2 := addOrderOf_eq_prime hTwo hP
  have hCard : Nat.card (AddSubgroup.zmultiples P) = 2 := (Nat.card_zmultiples P).trans hOrder
  letI : Finite (AddSubgroup.zmultiples P) :=
    Nat.finite_of_card_ne_zero (hCard ▸ (by decide : 2 ≠ 0))
  exact ⟨AddSubgroup.zmultiples P, Set.toFinite _, isAddCyclic_of_prime_card hCard, hCard⟩

open Classical in
private theorem kernelOfOrderTwo_points {F : Type*} [Field F] {E : WeierstrassCurve F}
    (P : E.toAffine.Point) (hP : P ≠ 0) (hNeg : -P = P) :
    (kernelOfOrderTwo P hP hNeg).points = {P} := by
  obtain ⟨Q, _, _, hQ⟩ := twoKernel_points (kernelOfOrderTwo P hP hNeg)
  have hm : P ∈ (kernelOfOrderTwo P hP hNeg).points := by
    rw [CyclicKernel.points, Finset.mem_erase, Set.Finite.mem_toFinset]
    exact ⟨hP, AddSubgroup.mem_zmultiples P⟩
  rw [hQ] at hm
  simpa only [Finset.mem_singleton.mp hm] using hQ

private theorem shortModel_y_zero_self_neg {F : Type*} [Field F] {a b x : F}
    (h : (shortModel a b).toAffine.Nonsingular x 0) :
    -Affine.Point.some x 0 h = Affine.Point.some x 0 h := by
  rw [Affine.Point.neg_some, Affine.Point.some.injEq]
  simp [Affine.negY, shortModel]

private theorem zeroModel_has_orderTwo_quotient {F : Type*} [Field F] [CharP F 11] :
    ∃ H : CyclicKernel (shortModel (0 : F) 1) 2,
      (veluQuotient H).IsElliptic ∧ ¬ VeluPreservesJ H := by
  have hxy : (shortModel (0 : F) 1).toAffine.Nonsingular (-1) 0 :=
    Affine.equation_iff_nonsingular.mp (by norm_num [Affine.equation_iff, shortModel])
  let P : (shortModel (0 : F) 1).toAffine.Point := .some (-1) 0 hxy
  have hP : P ≠ 0 := Affine.Point.some_ne_zero hxy
  have hNeg : -P = P := shortModel_y_zero_self_neg hxy
  let H := kernelOfOrderTwo P hP hNeg
  have h11 : (11 : F) = 0 := CharP.cast_eq_zero F 11
  have h22 : (22 : F) = 0 := by
    calc
      (22 : F) = 2 * 11 := by ring
      _ = 0 := by rw [h11, mul_zero]
  have hQ : veluQuotient H = shortModel (-15 : F) 0 := by
    rw [veluQuotient_singleton (kernelOfOrderTwo_points P hP hNeg)]
    have ha : (0 : F) - 5 * (3 * (-1) ^ 2 + 0) = -15 := by ring
    have hb : (1 : F) - 7 * ((-1) * (3 * (-1) ^ 2 + 0)) = 22 := by ring
    rw [ha, hb, h22]
  refine ⟨H, ⟨isUnit_iff_ne_zero.mpr ?_⟩, zeroModel_no_velu_preservesJ H⟩
  have hΔ : (shortModel (-15 : F) 0).Δ = 64 * 15 ^ 3 := by
    rw [shortModel_Δ]
    ring
  rw [hQ, hΔ]
  exact mul_ne_zero (natCast_ne_zero_char11 64 (by decide))
    (pow_ne_zero _ (natCast_ne_zero_char11 15 (by decide)))

/-- The counterexample has an order-two kernel with a nonsingular quotient that changes
the j-invariant. Its nonidentity point has coordinates `(-1, 0)`. -/
theorem degree_two_quotient_changes_j :
    ∃ H : CyclicKernel (geometricCurve zeroModel) 2,
      (veluQuotient H).IsElliptic ∧ ¬ VeluPreservesJ H := by
  have transport (E : WeierstrassCurve (AlgebraicClosure Field121))
      (he : geometricCurve zeroModel = E) [E.IsElliptic]
      (h : ∃ H : CyclicKernel E 2, (veluQuotient H).IsElliptic ∧ ¬ VeluPreservesJ H) :
      ∃ H : CyclicKernel (geometricCurve zeroModel) 2,
        (veluQuotient H).IsElliptic ∧ ¬ VeluPreservesJ H := by
    subst E
    exact h
  exact transport _ geometric_zeroModel_eq zeroModel_has_orderTwo_quotient

private theorem shortModel_j_of_a₆_zero {F : Type*} [Field F] (a : F)
    [(shortModel a 0).IsElliptic] : (shortModel a 0).j = 1728 := by
  rw [j, Units.inv_mul_eq_iff_eq_mul, coe_Δ', shortModel_c₄, shortModel_Δ]
  ring

private theorem specialModel_has_velu_loop {F : Type*} [Field F] [CharP F 11]
    [(shortModel (1 : F) 0).IsElliptic] :
    ∃ H : CyclicKernel (shortModel (1 : F) 0) 2, VeluPreservesJ H := by
  have hxy : (shortModel (1 : F) 0).toAffine.Nonsingular 0 0 :=
    Affine.equation_iff_nonsingular.mp (by simp [shortModel])
  let P : (shortModel (1 : F) 0).toAffine.Point := .some 0 0 hxy
  have hP : P ≠ 0 := Affine.Point.some_ne_zero hxy
  have hNeg : -P = P := shortModel_y_zero_self_neg hxy
  let H := kernelOfOrderTwo P hP hNeg
  have hQ : veluQuotient H = shortModel (-4 : F) 0 := by
    rw [veluQuotient_singleton (kernelOfOrderTwo_points P hP hNeg)]
    congr 1 <;> ring
  have hModel : (shortModel (-4 : F) 0).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [shortModel_Δ]
    have hnum : (-64 : F) * (-4) ^ 3 - 432 * 0 ^ 2 = 4096 := by ring
    rw [hnum]
    exact natCast_ne_zero_char11 4096 (by decide)
  have hEll : (veluQuotient H).IsElliptic := hQ ▸ hModel
  refine ⟨H, hEll, ?_⟩
  exact (j_congr hQ).trans
    ((shortModel_j_of_a₆_zero (-4)).trans (shortModel_j_of_a₆_zero 1).symm)

private noncomputable abbrev specialModel : WeierstrassCurve Field121 := shortModel 1 0

private instance {F : Type*} [Field F] [CharP F 11] :
    (shortModel (1 : F) 0).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [shortModel_Δ]
  simp only [one_pow, mul_one, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, neg_ne_zero]
  exact natCast_ne_zero_char11 64 (by decide)

/-- Equality of j-invariants can occur. The point `(0, 0)` on `y² = x³ + x`
gives a degree-two Vélu quotient with the same j-invariant over characteristic 11. -/
theorem degree_two_velu_loop_exists :
    ∃ (E : WeierstrassCurve Field121) (_ : E.IsElliptic),
      Supersingular 11 E ∧ ∃ H : CyclicKernel (geometricCurve E) 2, VeluPreservesJ H := by
  refine ⟨specialModel, inferInstance, specialModel_supersingular, ?_⟩
  have hE : geometricCurve specialModel = shortModel (1 : AlgebraicClosure Field121) 0 := by
    change (shortModel (1 : Field121) 0).baseChange _ = _
    rw [shortModel_baseChange, map_one, map_zero]
  have hfree (E : WeierstrassCurve (AlgebraicClosure Field121))
      (he : geometricCurve specialModel = E) [E.IsElliptic]
      (hE : ∃ H : CyclicKernel E 2, VeluPreservesJ H) :
      ∃ H : CyclicKernel (geometricCurve specialModel) 2, VeluPreservesJ H := by
    subst E
    exact hE
  exact hfree _ hE specialModel_has_velu_loop

end OMA.S_mo_232844

open OMA.S_mo_232844 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232844.main) := by
  intro h
  exact no_degree_two_endomorphism (h 11 2 (by decide) (by decide) zeroModel
    zeroModel_supersingular).1
