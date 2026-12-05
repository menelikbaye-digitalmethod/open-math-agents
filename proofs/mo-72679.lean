import OMAStatements.S_mo_72679

/-!
# Disproof of uniform quadratic remainder bound over valuation rings

Disproves `OMA.S_mo_72679.main` over `R := PowerSeries ℚ`, where `2` is a unit, by taking
`a = s ^ 2 + u ^ 2 * t ^ 2`, `b = 2 * u ^ 2 * s * t`, and `c = u ^ 4 * t ^ 2` with `u = PowerSeries.X`.
The discriminant `b ^ 2 - 4 * a * c = -4 * u ^ 6 * t ^ 4` has coefficients divisible by `u ^ 6`,
so any remainder `a', b', c'` satisfying `(value coeff) ^ 2 ≤ value (u ^ 6)` has all coefficients
divisible by `u ^ 3`. Evaluating at `t = 1` and truncating modulo `u ^ 3` yields an algebraic
contradiction in `ℚ[s]`.
-/

namespace OMA.P72679

open OMA.S_mo_72679

private abbrev R : Type := PowerSeries ℚ

private noncomputable def u : R := PowerSeries.X

private structure Trunc3 (A : Type*) where
  c0 : A
  c1 : A
  c2 : A

private lemma trunc3_ext {A : Type*} {x y : Trunc3 A}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x
  cases y
  congr

private instance instZeroTrunc3 {A : Type*} [Zero A] : Zero (Trunc3 A) := ⟨⟨0, 0, 0⟩⟩
private instance instOneTrunc3 {A : Type*} [Zero A] [One A] : One (Trunc3 A) := ⟨⟨1, 0, 0⟩⟩
private instance instAddTrunc3 {A : Type*} [Add A] : Add (Trunc3 A) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
private instance instNegTrunc3 {A : Type*} [Neg A] : Neg (Trunc3 A) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩
private instance instSubTrunc3 {A : Type*} [Sub A] : Sub (Trunc3 A) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩
private instance instMulTrunc3 {A : Type*} [Add A] [Mul A] : Mul (Trunc3 A) :=
  ⟨fun x y => ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩⟩
private instance instNatCastTrunc3 {A : Type*} [Zero A] [NatCast A] : NatCast (Trunc3 A) :=
  ⟨fun n => ⟨(n : A), 0, 0⟩⟩
private instance instIntCastTrunc3 {A : Type*} [Zero A] [IntCast A] : IntCast (Trunc3 A) :=
  ⟨fun z => ⟨(z : A), 0, 0⟩⟩

@[simp] private lemma c0_zero {A : Type*} [Zero A] : (0 : Trunc3 A).c0 = 0 := rfl
@[simp] private lemma c1_zero {A : Type*} [Zero A] : (0 : Trunc3 A).c1 = 0 := rfl
@[simp] private lemma c2_zero {A : Type*} [Zero A] : (0 : Trunc3 A).c2 = 0 := rfl
@[simp] private lemma c0_one {A : Type*} [Zero A] [One A] : (1 : Trunc3 A).c0 = 1 := rfl
@[simp] private lemma c1_one {A : Type*} [Zero A] [One A] : (1 : Trunc3 A).c1 = 0 := rfl
@[simp] private lemma c2_one {A : Type*} [Zero A] [One A] : (1 : Trunc3 A).c2 = 0 := rfl
@[simp] private lemma c0_add {A : Type*} [Add A] (x y : Trunc3 A) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private lemma c1_add {A : Type*} [Add A] (x y : Trunc3 A) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] private lemma c2_add {A : Type*} [Add A] (x y : Trunc3 A) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] private lemma c0_neg {A : Type*} [Neg A] (x : Trunc3 A) : (-x).c0 = -x.c0 := rfl
@[simp] private lemma c1_neg {A : Type*} [Neg A] (x : Trunc3 A) : (-x).c1 = -x.c1 := rfl
@[simp] private lemma c2_neg {A : Type*} [Neg A] (x : Trunc3 A) : (-x).c2 = -x.c2 := rfl
@[simp] private lemma c0_sub {A : Type*} [Sub A] (x y : Trunc3 A) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] private lemma c1_sub {A : Type*} [Sub A] (x y : Trunc3 A) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] private lemma c2_sub {A : Type*} [Sub A] (x y : Trunc3 A) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] private lemma c0_mul {A : Type*} [Add A] [Mul A] (x y : Trunc3 A) :
    (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] private lemma c1_mul {A : Type*} [Add A] [Mul A] (x y : Trunc3 A) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] private lemma c2_mul {A : Type*} [Add A] [Mul A] (x y : Trunc3 A) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl
@[simp] private lemma c0_natCast {A : Type*} [Zero A] [NatCast A] (n : ℕ) :
    (n : Trunc3 A).c0 = n := rfl
@[simp] private lemma c1_natCast {A : Type*} [Zero A] [NatCast A] (n : ℕ) :
    (n : Trunc3 A).c1 = 0 := rfl
@[simp] private lemma c2_natCast {A : Type*} [Zero A] [NatCast A] (n : ℕ) :
    (n : Trunc3 A).c2 = 0 := rfl
@[simp] private lemma c0_intCast {A : Type*} [Zero A] [IntCast A] (z : ℤ) :
    (z : Trunc3 A).c0 = z := rfl
@[simp] private lemma c1_intCast {A : Type*} [Zero A] [IntCast A] (z : ℤ) :
    (z : Trunc3 A).c1 = 0 := rfl
@[simp] private lemma c2_intCast {A : Type*} [Zero A] [IntCast A] (z : ℤ) :
    (z : Trunc3 A).c2 = 0 := rfl

private instance instCommRingTrunc3 {A : Type*} [CommRing A] : CommRing (Trunc3 A) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc x y z := by apply trunc3_ext <;> simp <;> ring
  zero_add x := by apply trunc3_ext <;> simp
  add_zero x := by apply trunc3_ext <;> simp
  add_comm x y := by apply trunc3_ext <;> simp <;> ring
  neg_add_cancel x := by apply trunc3_ext <;> simp
  sub_eq_add_neg x y := by apply trunc3_ext <;> simp <;> ring
  mul_assoc x y z := by apply trunc3_ext <;> simp <;> ring
  one_mul x := by apply trunc3_ext <;> simp
  mul_one x := by apply trunc3_ext <;> simp
  zero_mul x := by apply trunc3_ext <;> simp
  mul_zero x := by apply trunc3_ext <;> simp
  mul_comm x y := by apply trunc3_ext <;> simp <;> ring
  left_distrib x y z := by apply trunc3_ext <;> simp <;> ring
  right_distrib x y z := by apply trunc3_ext <;> simp <;> ring
  natCast_zero := by apply trunc3_ext <;> simp
  natCast_succ n := by apply trunc3_ext <;> simp
  intCast_ofNat n := by apply trunc3_ext <;> simp
  intCast_negSucc n := by apply trunc3_ext <;> simp

private lemma antidiag_zero (f g : ℕ → ℚ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0, f p.1 * g p.2) = f 0 * g 0 := by
  simp

private lemma antidiag_one (f g : ℕ → ℚ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1, f p.1 * g p.2) = f 0 * g 1 + f 1 * g 0 := by
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp

private lemma antidiag_two (f g : ℕ → ℚ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal 2, f p.1 * g p.2) =
      f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp [add_assoc, add_comm, add_left_comm]

private noncomputable def psToTrunc3 : R →+* Trunc3 (Polynomial ℚ) where
  toFun r := ⟨Polynomial.C (PowerSeries.coeff 0 r),
    Polynomial.C (PowerSeries.coeff 1 r), Polynomial.C (PowerSeries.coeff 2 r)⟩
  map_one' := by
    apply trunc3_ext <;> simp
  map_mul' r s := by
    apply trunc3_ext <;> simp only [PowerSeries.coeff_mul, c0_mul, c1_mul, c2_mul]
    · rw [antidiag_zero (fun k => PowerSeries.coeff k r) (fun k => PowerSeries.coeff k s), map_mul]
    · rw [antidiag_one (fun k => PowerSeries.coeff k r) (fun k => PowerSeries.coeff k s),
        map_add, map_mul, map_mul]
    · rw [antidiag_two (fun k => PowerSeries.coeff k r) (fun k => PowerSeries.coeff k s),
        map_add, map_add, map_mul, map_mul, map_mul]
  map_zero' := by apply trunc3_ext <;> simp
  map_add' r s := by apply trunc3_ext <;> simp [map_add]

private noncomputable def evalTrunc3 : CoeffRing R →+* Trunc3 (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom psToTrunc3 fun i => if i = 0 then ⟨Polynomial.X, 0, 0⟩ else 1

private lemma psToTrunc3_of_u3_dvd {r : R} (hdvd : u ^ 3 ∣ r) : psToTrunc3 r = 0 := by
  have hzero : ∀ m < 3, PowerSeries.coeff m r = 0 :=
    PowerSeries.X_pow_dvd_iff.mp hdvd
  apply trunc3_ext
  · change Polynomial.C (PowerSeries.coeff 0 r) = 0
    rw [hzero 0 (by omega), map_zero]
  · change Polynomial.C (PowerSeries.coeff 1 r) = 0
    rw [hzero 1 (by omega), map_zero]
  · change Polynomial.C (PowerSeries.coeff 2 r) = 0
    rw [hzero 2 (by omega), map_zero]

private lemma evalTrunc3_zero_of_coeff_dvd {p : CoeffRing R}
    (hp : ∀ m, u ^ 3 ∣ p.coeff m) : evalTrunc3 p = 0 := by
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, evalTrunc3, MvPolynomial.eval₂Hom_C,
    psToTrunc3_of_u3_dvd (hp m), zero_mul]

private lemma value_le_one (r : R) : value r ≤ 1 :=
  (ValuationRing.mem_integer_iff R (FractionRing R) (algebraMap R (FractionRing R) r)).mpr ⟨r, rfl⟩

private lemma value_zero : value (0 : R) = 0 := by
  simp [value]

private lemma dvd_of_value_le {x y : R} (h : value x ≤ value y) : y ∣ x := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, IsFractionRing.injective R (FractionRing R) ?_⟩
  simpa [Algebra.smul_def, mul_comm] using hc.symm

private lemma u3_dvd_of_sq_le {r : R} (h : value r ^ 2 ≤ value (u ^ 6)) : u ^ 3 ∣ r := by
  have hu6 : value (u ^ 6) = value (u ^ 3) ^ 2 := by
    simp only [value, map_pow]
    rw [← pow_mul]
  rw [hu6] at h
  have hle : value r ≤ value (u ^ 3) :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  exact dvd_of_value_le hle

private lemma two_isUnit_R : IsUnit (2 : R) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_ofNat]
  norm_num

private noncomputable def aPoly : CoeffRing R :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.C (u ^ 2) * MvPolynomial.X 1 ^ 2

private noncomputable def bPoly : CoeffRing R :=
  MvPolynomial.C (2 * u ^ 2) * MvPolynomial.X 0 * MvPolynomial.X 1

private noncomputable def cPoly : CoeffRing R :=
  MvPolynomial.C (u ^ 4) * MvPolynomial.X 1 ^ 2

private lemma aPoly_hom : aPoly.IsHomogeneous 2 := by
  refine ((MvPolynomial.isHomogeneous_X R 0).pow 2).add ?_
  change (MvPolynomial.C (u ^ 2) * MvPolynomial.X (1 : Fin 2) ^ 2).IsHomogeneous (0 + 1 * 2)
  exact (@MvPolynomial.isHomogeneous_C (Fin 2) R _ (u ^ 2)).mul
    ((MvPolynomial.isHomogeneous_X R 1).pow 2)

private lemma bPoly_hom : bPoly.IsHomogeneous 2 := by
  have h01 : (MvPolynomial.C (2 * u ^ 2) * MvPolynomial.X (0 : Fin 2)).IsHomogeneous 1 := by
    change (MvPolynomial.C (2 * u ^ 2) * MvPolynomial.X (0 : Fin 2)).IsHomogeneous (0 + 1)
    exact (@MvPolynomial.isHomogeneous_C (Fin 2) R _ (2 * u ^ 2)).mul
      (MvPolynomial.isHomogeneous_X R 0)
  exact h01.mul (MvPolynomial.isHomogeneous_X R 1)

private lemma cPoly_hom : cPoly.IsHomogeneous 2 := by
  change (MvPolynomial.C (u ^ 4) * MvPolynomial.X (1 : Fin 2) ^ 2).IsHomogeneous (0 + 1 * 2)
  exact (@MvPolynomial.isHomogeneous_C (Fin 2) R _ (u ^ 4)).mul
    ((MvPolynomial.isHomogeneous_X R 1).pow 2)

private lemma disc_eq :
    bPoly ^ 2 - 4 * aPoly * cPoly = MvPolynomial.C (-4 * u ^ 6) * MvPolynomial.X 1 ^ 4 := by
  unfold aPoly bPoly cPoly
  simp only [map_mul, map_neg, map_ofNat, map_pow]
  ring

private lemma disc_value_le (m : Fin 2 →₀ ℕ) :
    value ((bPoly ^ 2 - 4 * aPoly * cPoly).coeff m) ≤ value (u ^ 6) := by
  rw [disc_eq]
  have hX4 : (MvPolynomial.X (1 : Fin 2) ^ 4 : CoeffRing R) =
      MvPolynomial.monomial (Finsupp.single 1 4) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hX4, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  split_ifs
  · have hmul : value (-4 * u ^ 6) = value (-4 : R) * value (u ^ 6) := by
      simp [value]
    rw [hmul]
    exact mul_le_of_le_one_left zero_le (value_le_one (-4 : R))
  · rw [value_zero]
    exact zero_le

private lemma evalTrunc3_u : psToTrunc3 u = ⟨0, 1, 0⟩ := by
  apply trunc3_ext
  · change Polynomial.C (PowerSeries.coeff 0 (PowerSeries.X : R)) = 0
    simp
  · change Polynomial.C (PowerSeries.coeff 1 (PowerSeries.X : R)) = 1
    simp
  · change Polynomial.C (PowerSeries.coeff 2 (PowerSeries.X : R)) = 0
    rw [PowerSeries.coeff_X]
    simp

private lemma evalTrunc3_u2 : psToTrunc3 (u ^ 2) = ⟨0, 0, 1⟩ := by
  rw [map_pow, evalTrunc3_u, pow_two]
  apply trunc3_ext <;> simp

private lemma evalTrunc3_u4 : psToTrunc3 (u ^ 4) = 0 := by
  apply psToTrunc3_of_u3_dvd
  exact ⟨u, by ring⟩

private lemma evalTrunc3_2u2 : psToTrunc3 (2 * u ^ 2) = ⟨0, 0, 2⟩ := by
  rw [two_mul, map_add, evalTrunc3_u2]
  apply trunc3_ext
  · simp
  · simp
  · simp only [c2_add]; norm_num

private lemma evalTrunc3_a : evalTrunc3 aPoly = ⟨Polynomial.X ^ 2, 0, 1⟩ := by
  unfold aPoly
  simp only [map_add, map_mul, map_pow, evalTrunc3, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X']
  rw [← map_pow, evalTrunc3_u2]
  apply trunc3_ext <;> simp [pow_two]

private lemma evalTrunc3_b : evalTrunc3 bPoly = ⟨0, 0, 2 * Polynomial.X⟩ := by
  unfold bPoly
  rw [map_mul, map_mul, evalTrunc3, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X', evalTrunc3_2u2]
  apply trunc3_ext <;> simp

private lemma evalTrunc3_c : evalTrunc3 cPoly = 0 := by
  unfold cPoly
  simp only [map_mul, map_pow, evalTrunc3, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  rw [← map_pow, evalTrunc3_u4, zero_mul]

private lemma trunc3_contradiction (D E F : Trunc3 (Polynomial ℚ))
    (ha : evalTrunc3 aPoly = D * E ^ 2)
    (hb : evalTrunc3 bPoly = 2 * D * E * F)
    (hc : evalTrunc3 cPoly = D * F ^ 2) : False := by
  rw [evalTrunc3_a] at ha
  rw [evalTrunc3_b] at hb
  rw [evalTrunc3_c] at hc
  rw [pow_two E] at ha
  rw [pow_two F] at hc
  rw [show (2 : Trunc3 (Polynomial ℚ)) * D * E * F = D * E * F + D * E * F by ring] at hb
  have ha0 : Polynomial.X ^ 2 = D.c0 * E.c0 ^ 2 := by
    have h0 := congrArg Trunc3.c0 ha
    simp only [c0_mul] at h0
    rw [h0]; ring
  have ha1 : (0 : Polynomial ℚ) = D.c0 * (2 * E.c0 * E.c1) + D.c1 * E.c0 ^ 2 := by
    have h1 := congrArg Trunc3.c1 ha
    simp only [c1_mul, c0_mul] at h1
    rw [h1]; ring
  have ha2 : (1 : Polynomial ℚ) =
      D.c0 * (E.c1 ^ 2 + 2 * E.c0 * E.c2) + D.c1 * (2 * E.c0 * E.c1) + D.c2 * E.c0 ^ 2 := by
    have h2 := congrArg Trunc3.c2 ha
    simp only [c2_mul, c1_mul, c0_mul] at h2
    rw [h2]; ring
  have hb2 : 2 * Polynomial.X =
      2 * (D.c0 * (E.c0 * F.c2 + E.c1 * F.c1 + E.c2 * F.c0) +
        D.c1 * (E.c0 * F.c1 + E.c1 * F.c0) + D.c2 * (E.c0 * F.c0)) := by
    have h2 := congrArg Trunc3.c2 hb
    simp only [c2_add, c2_mul, c1_mul, c0_mul] at h2
    rw [h2]; ring
  have hc0 : (0 : Polynomial ℚ) = D.c0 * F.c0 ^ 2 := by
    have h0 := congrArg Trunc3.c0 hc
    simp only [c0_mul, c0_zero] at h0
    rw [h0]; ring
  have hc2 : (0 : Polynomial ℚ) =
      D.c0 * (F.c0 * F.c2 + F.c1 * F.c1 + F.c2 * F.c0) +
        D.c1 * (F.c0 * F.c1 + F.c1 * F.c0) + D.c2 * F.c0 ^ 2 := by
    have h2 := congrArg Trunc3.c2 hc
    simp only [c2_mul, c1_mul, c0_mul, c2_zero] at h2
    rw [h2]; ring
  have hD0_ne : D.c0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha0
    exact (pow_ne_zero 2 Polynomial.X_ne_zero) ha0
  have hE0_ne : E.c0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at ha0
    exact (pow_ne_zero 2 Polynomial.X_ne_zero) ha0
  have hF0 : F.c0 = 0 := by
    have hsq : F.c0 ^ 2 = 0 := (mul_eq_zero.mp hc0.symm).resolve_left hD0_ne
    exact sq_eq_zero_iff.mp hsq
  rw [hF0] at hc2 hb2
  simp only [zero_mul, mul_zero, add_zero, zero_add] at hc2 hb2
  have hF1 : F.c1 = 0 := by
    have hsq : F.c1 ^ 2 = 0 := by
      have : D.c0 * F.c1 ^ 2 = 0 := by
        rw [hc2]; ring
      exact (mul_eq_zero.mp this).resolve_left hD0_ne
    exact sq_eq_zero_iff.mp hsq
  rw [hF1] at hb2
  simp only [mul_zero, add_zero] at hb2
  have hDEF : D.c0 * E.c0 * F.c2 = Polynomial.X := by
    have h2 : (2 : Polynomial ℚ) * (D.c0 * E.c0 * F.c2) = 2 * Polynomial.X := by
      rw [hb2]; ring
    exact mul_left_cancel₀ (by norm_num) h2
  have hDF2 : D.c0 * F.c2 ^ 2 = 1 := by
    have hsq : (D.c0 * E.c0 ^ 2) * (D.c0 * F.c2 ^ 2) = (D.c0 * E.c0 ^ 2) * 1 := by
      calc (D.c0 * E.c0 ^ 2) * (D.c0 * F.c2 ^ 2)
          = (D.c0 * E.c0 * F.c2) ^ 2 := by ring
        _ = Polynomial.X ^ 2 := by rw [hDEF]
        _ = D.c0 * E.c0 ^ 2 := ha0
        _ = (D.c0 * E.c0 ^ 2) * 1 := (mul_one _).symm
    exact mul_left_cancel₀ (mul_ne_zero hD0_ne (pow_ne_zero 2 hE0_ne)) hsq
  have hD0_eval : D.c0.eval 0 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) hDF2
    simp [h0] at hev
  have hE0_eval : E.c0.eval 0 = 0 := by
    have hev := congrArg (Polynomial.eval 0) ha0
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hev
    have hsq : E.c0.eval 0 ^ 2 = 0 := (mul_eq_zero.mp hev.symm).resolve_left hD0_eval
    exact sq_eq_zero_iff.mp hsq
  obtain ⟨E0', hE0'⟩ : Polynomial.X ∣ E.c0 :=
    Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hE0_eval)
  have hDE0' : D.c0 * E0' ^ 2 = 1 := by
    have hmul : Polynomial.X ^ 2 * (D.c0 * E0' ^ 2) = Polynomial.X ^ 2 * 1 := by
      calc Polynomial.X ^ 2 * (D.c0 * E0' ^ 2)
          = D.c0 * (Polynomial.X * E0') ^ 2 := by ring
        _ = D.c0 * E.c0 ^ 2 := by rw [← hE0']
        _ = Polynomial.X ^ 2 := ha0.symm
        _ = Polynomial.X ^ 2 * 1 := (mul_one _).symm
    exact mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) hmul
  have hE0'_eval : E0'.eval 0 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) hDE0'
    simp [h0] at hev
  have ha1' : Polynomial.X * (2 * D.c0 * E0' * E.c1 + Polynomial.X * (D.c1 * E0' ^ 2)) = 0 := by
    calc Polynomial.X * (2 * D.c0 * E0' * E.c1 + Polynomial.X * (D.c1 * E0' ^ 2))
        = D.c0 * (2 * (Polynomial.X * E0') * E.c1) + D.c1 * (Polynomial.X * E0') ^ 2 := by ring
      _ = D.c0 * (2 * E.c0 * E.c1) + D.c1 * E.c0 ^ 2 := by rw [← hE0']
      _ = 0 := ha1.symm
  have ha1_div : 2 * D.c0 * E0' * E.c1 + Polynomial.X * (D.c1 * E0' ^ 2) = 0 :=
    (mul_eq_zero.mp ha1').resolve_left Polynomial.X_ne_zero
  have hE1_eval : E.c1.eval 0 = 0 := by
    have hev := congrArg (Polynomial.eval 0) ha1_div
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      zero_mul, add_zero, Polynomial.eval_zero] at hev
    have h2D0 : 2 * D.c0.eval 0 * E0'.eval 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hD0_eval) hE0'_eval
    exact (mul_eq_zero.mp hev).resolve_left h2D0
  have ha2_eval := congrArg (Polynomial.eval 0) ha2
  simp [hE0_eval, hE1_eval] at ha2_eval

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_72679.main) := by
  intro hmain
  rcases hmain R two_isUnit_R aPoly bPoly cPoly 2 2 2
      aPoly_hom bPoly_hom cPoly_hom rfl (value (u ^ 6)) disc_value_le with
    ⟨d, e, f, a', b', c', ha, hb, hc, ha', hb', hc'⟩
  have hTa := congrArg evalTrunc3 ha
  have hTb := congrArg evalTrunc3 hb
  have hTc := congrArg evalTrunc3 hc
  rw [map_add, map_mul, map_pow, evalTrunc3_zero_of_coeff_dvd (fun m => u3_dvd_of_sq_le (ha' m)),
    add_zero] at hTa
  rw [map_add, map_mul, map_mul, map_mul, map_ofNat,
    evalTrunc3_zero_of_coeff_dvd (fun m => u3_dvd_of_sq_le (hb' m)), add_zero] at hTb
  rw [map_add, map_mul, map_pow, evalTrunc3_zero_of_coeff_dvd (fun m => u3_dvd_of_sq_le (hc' m)),
    add_zero] at hTc
  exact trunc3_contradiction (evalTrunc3 d) (evalTrunc3 e) (evalTrunc3 f) hTa hTb hTc

end OMA.P72679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72679.main) :=
  OMA.P72679.disproof_aux
