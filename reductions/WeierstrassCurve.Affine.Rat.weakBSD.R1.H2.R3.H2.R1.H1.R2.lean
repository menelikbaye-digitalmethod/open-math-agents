import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1
import Mathlib

/-!
# Quadratic discriminant descent for dyadic Tate–Shafarevich groups

For a rational elliptic curve with a nonzero point of order two over K,
adjoining a square root of its rational discriminant gives the least extension
of K splitting the two-division polynomial. In odd degree the extension is
trivial or quadratic according to the square class over the rationals. Reduce
the arithmetic input to the equations y²=x(x−(s−r))(x−(t−r)) over these
fields, and use finite-kernel comparison across the proper quadratic extensions.

The coefficient and geometric-point comparisons are adapted from the Apache-2.0
reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2, generalized
to number-field coefficients. Its coordinate calculations credit Michael Stoll
and the merged weakBSD.R1.H1 proof by nijv.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2

open Polynomial IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1
open scoped Classical

/-- In characteristic zero a nonidentity point fixed by negation has a
unique ordinate, and its abscissa is a root of the division cubic. -/
theorem hasTwo_iff_root {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) ↔ ∃ x : K, E.twoTorsionPolynomial.toPoly.IsRoot x := by
  classical
  constructor
  · rintro ⟨P,hP,h₂⟩
    have hneg : -P = P := neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using h₂)
    cases P with
    | zero => exact (hP rfl).elim
    | some x y h =>
      refine ⟨x,?_⟩
      have hy := (Point.some.inj (Point.neg_some h ▸ hneg)).2
      change E.negY x y = y at hy
      simp only [negY] at hy
      have he := (equation_iff ..).mp h.1
      simp [Polynomial.IsRoot,WeierstrassCurve.twoTorsionPolynomial,Cubic.toPoly,
        WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
      linear_combination -4*he - (E.a₁*x+E.a₃+2*y)*hy
  · rintro ⟨x,hx⟩
    exact exists_order_two_of_root E x hx

theorem baseChange_hasTwo_iff (K : Type*) [Field K] [Algebra ℚ K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) ↔ ∃ x : K, aeval x E.twoTorsionPolynomial.toPoly = 0 := by
  let : (E.baseChange K).IsElliptic := by
    change (E.map (algebraMap ℚ K)).IsElliptic
    infer_instance
  have hmap : (E.baseChange K).twoTorsionPolynomial =
      Cubic.map (algebraMap ℚ K) E.twoTorsionPolynomial := by
    change (E.map (algebraMap ℚ K)).twoTorsionPolynomial = _
    simp [WeierstrassCurve.twoTorsionPolynomial,Cubic.map]
  rw [hasTwo_iff_root,hmap,Cubic.map_toPoly]
  simp only [IsRoot,eval_map]
  rfl

/-- A cubic with a rational root gains no roots in an odd-degree extension.
This holds in all odd degrees, including non-Galois extensions. -/
theorem odd_degree_roots_descend {p : ℚ[X]} (hd : p.natDegree = 3)
    {r : ℚ} (hr : p.IsRoot r) (K : Type*) [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (hodd : Odd (Module.finrank ℚ K)) {x : K}
    (hx : aeval x p = 0) : ∃ q : ℚ, p.IsRoot q ∧ algebraMap ℚ K q = x := by
  obtain ⟨f,hf⟩ := dvd_iff_isRoot.2 hr
  have hfn : f ≠ 0 := by intro h; simp [hf,h] at hd
  have hfdeg := hd
  rw [hf,natDegree_mul (X_sub_C_ne_zero r) hfn,natDegree_X_sub_C] at hfdeg
  rw [hf,map_mul,aeval_sub,aeval_X,aeval_C] at hx
  rcases mul_eq_zero.1 hx with h|h
  · exact ⟨r,hr,(sub_eq_zero.1 h).symm⟩
  · have hi : IsIntegral ℚ x := (show IsAlgebraic ℚ x from ⟨f,hfn,h⟩).isIntegral
    have hle := natDegree_le_of_dvd (minpoly.dvd ℚ x h) hfn
    have hpos := minpoly.natDegree_pos hi
    have hdiv := minpoly.degree_dvd hi
    have hne : (minpoly ℚ x).natDegree ≠ 2 := by
      intro he
      rw [he] at hdiv
      obtain ⟨t,ht⟩ := hodd
      omega
    obtain ⟨q,hq⟩ := minpoly.natDegree_eq_one_iff.1 (show (minpoly ℚ x).natDegree = 1 by omega)
    refine ⟨q,?_,hq⟩
    apply (algebraMap ℚ K).injective
    change algebraMap ℚ K (p.eval q) = algebraMap ℚ K 0
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval,hq,map_zero,hf,map_mul,h,mul_zero]

/-- Once a separable cubic has one root, its splitting obstruction is
exactly the square class of its discriminant. -/
theorem splits_iff_square {F : Type*} [Field F] [CharZero F] (P : Cubic F)
    (ha : P.a ≠ 0) (hd : P.discr ≠ 0) {r : F} (hr : P.toPoly.IsRoot r) :
    P.toPoly.Splits ↔ IsSquare P.discr := by
  constructor
  · intro hs
    obtain ⟨x,y,z,hR⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id F) ha).1
      (by simpa using hs)
    exact (isSquare_iff_exists_sq _).2 ⟨_,Cubic.discr_eq_prod_three_roots ha hR⟩
  · rintro hsq
    obtain ⟨d,hd'⟩ := hsq.exists_sq
    let B := P.b+P.a*r
    let C₀ := P.c+B*r
    let D := 3*P.a*r^2+2*P.b*r+P.c
    have he : P.a*r^3+P.b*r^2+P.c*r+P.d = 0 := by
      simpa [IsRoot,Cubic.toPoly] using hr
    have hfac : P.discr = D^2*(B^2-4*P.a*C₀) := by
      rw [Cubic.discr,show P.d = -(P.a*r^3+P.b*r^2+P.c*r) by linear_combination he]
      dsimp [D,B,C₀]
      ring
    have hD : D ≠ 0 := by intro hz; simp [hz] at hfac; contradiction
    let u := d/D
    have hu : u^2 = B^2-4*P.a*C₀ := by
      dsimp [u]
      rw [div_pow,div_eq_iff (pow_ne_zero _ hD)]
      linear_combination hfac - hd'
    let s := (-B+u)/(2*P.a)
    let t := (-B-u)/(2*P.a)
    have hsum : P.a*(s+t) = -B := by
      dsimp [s,t]; field_simp; ring
    have hprod : P.a*(s*t) = C₀ := by
      dsimp [s,t]; field_simp
      linear_combination -hu
    have hbc : P.b = P.a * -(r+s+t) := by
      dsimp [B] at hsum
      linear_combination hsum
    have hcc : P.c = P.a*(r*s+r*t+s*t) := by
      dsimp [C₀] at hprod
      linear_combination -r*hsum - hprod
    have hdc : P.d = P.a * -(r*s*t) := by
      dsimp [C₀,B] at hprod
      linear_combination he + r*hprod
    have hf : P.toPoly = C P.a*(X-C r)*(X-C s)*(X-C t) := by
      rw [Cubic.C_mul_prod_X_sub_C_eq]
      congr 1
      exact Cubic.ext rfl hbc hcc hdc
    rw [hf]
    exact (((Splits.C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

/-- Square classes of rationals remain distinct in an odd-degree extension. -/
theorem rational_square_iff (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hodd : Odd (Module.finrank ℚ K)) (d : ℚ) :
    IsSquare (algebraMap ℚ K d) ↔ IsSquare d := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.exists_sq
    let p : ℚ[X] := X*(X^2-C d)
    have hd : p.natDegree = 3 := by
      dsimp [p]; compute_degree!
    have hr : p.IsRoot 0 := by simp [p,IsRoot]
    have hroot : aeval x p = 0 := by simp [p,hx]
    obtain ⟨q,_,hq⟩ := odd_degree_roots_descend hd hr K hodd hroot
    apply (isSquare_iff_exists_sq _).2
    refine ⟨q,(algebraMap ℚ K).injective ?_⟩
    rwa [map_pow,hq]
  · exact fun h => h.map (algebraMap ℚ K)

/-- Over any field containing one nonzero point of order two, the roots
split exactly when the original discriminant becomes a square. -/
theorem division_splits_iff_over (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type*) [Field K] [CharZero K] [DecidableEq K] [Algebra ℚ K]
     (he : (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0)) :
    (E.twoTorsionPolynomial.toPoly.map (algebraMap ℚ K)).Splits ↔ IsSquare (algebraMap ℚ K E.Δ) := by
  let P := Cubic.map (algebraMap ℚ K) E.twoTorsionPolynomial
  obtain ⟨x,hx⟩ := (baseChange_hasTwo_iff K E).1 he
  have hr : P.toPoly.IsRoot x := by
    rw [show P.toPoly = _ from Cubic.map_toPoly ..,IsRoot,eval_map]; exact hx
  have ha : P.a ≠ 0 := by norm_num [P,Cubic.map,WeierstrassCurve.twoTorsionPolynomial]
  have hd : P.discr = algebraMap ℚ K E.twoTorsionPolynomial.discr := by
    simp [P,Cubic.discr,Cubic.map]
  have hn : P.discr ≠ 0 := by
    rw [hd,_root_.map_ne_zero]
    exact E.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (by norm_num)
  rw [show E.twoTorsionPolynomial.toPoly.map (algebraMap ℚ K) = P.toPoly from (Cubic.map_toPoly ..).symm]
  rw [splits_iff_square P ha hn hr,hd,E.twoTorsionPolynomial_discr,map_mul,map_ofNat]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h.exists_sq
    exact (isSquare_iff_exists_sq _).2 ⟨x/4,by linear_combination hx/16⟩
  · intro h
    exact (show IsSquare (16:K) from ⟨4,by norm_num⟩).mul h

private theorem square_iff_mem (d : ℚ) (w : (AlgebraicClosure ℚ)) (hw : w^2 = algebraMap ℚ (AlgebraicClosure ℚ) d)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) : IsSquare (algebraMap ℚ L d) ↔ w ∈ L := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := h.exists_sq
    have he : w^2 = (s : (AlgebraicClosure ℚ))^2 := by
      rw [hw]
      exact (congrArg L.val hs).trans (map_pow L.val s 2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 he with he | he
    · exact he ▸ s.property
    · exact he ▸ L.neg_mem s.property
  · intro hm
    refine (isSquare_iff_exists_sq _).2 ⟨⟨w,hm⟩,?_⟩
    apply L.val.injective
    exact (map_pow L.val (⟨w,hm⟩ : L) 2).symm ▸ hw.symm

/-- The least extension of a qualifying field K inside the fixed closure
that splits the two-division polynomial is K joined with the square root
of the original rational discriminant. -/
theorem splitting_compositum (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (he : (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0))
    (w : (AlgebraicClosure ℚ)) (hw : w^2 = algebraMap ℚ (AlgebraicClosure ℚ) E.Δ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (hle : K ≤ L) :
    (E.twoTorsionPolynomial.toPoly.map (algebraMap ℚ L)).Splits ↔ K ⊔ ℚ⟮w⟯ ≤ L := by
  obtain ⟨x,hx⟩ := (baseChange_hasTwo_iff K E).1 he
  have hl : (∃ P : (E.baseChange L).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) := by
    apply (baseChange_hasTwo_iff L E).2
    let i := IntermediateField.inclusion hle
    refine ⟨i x,?_⟩
    exact (aeval_algHom_apply i x _).trans ((congrArg i hx).trans (map_zero i))
  rw [division_splits_iff_over E L hl,square_iff_mem E.Δ w hw,sup_le_iff,
    adjoin_simple_le_iff,and_iff_right hle]

/-- The extra degree for full two-torsion is exactly one or two, according
to the square class over the original odd-degree field. -/
theorem relative_degree (d : ℚ) (w : (AlgebraicClosure ℚ)) (hw : w^2 = algebraMap ℚ (AlgebraicClosure ℚ) d)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] (hodd : Odd (Module.finrank ℚ K)) :
    (IsSquare d → Module.finrank K (K⟮w⟯) = 1) ∧
    (¬IsSquare d → Module.finrank K (K⟮w⟯) = 2) := by
  have hmem := (rational_square_iff K hodd d).symm.trans (square_iff_mem d w hw K)
  have hbase : w ∈ (⊥ : IntermediateField K (AlgebraicClosure ℚ)) ↔ w ∈ K := by
    change (∃ s : K, (s : (AlgebraicClosure ℚ)) = w) ↔ _
    exact ⟨fun ⟨s,hs⟩ => hs ▸ s.property,fun h => ⟨⟨w,h⟩,rfl⟩⟩
  have hone : Module.finrank K K⟮w⟯ = 1 ↔ w ∈ K := finrank_adjoin_simple_eq_one_iff.trans hbase
  refine ⟨fun h => hone.2 (hmem.1 h),fun h => ?_⟩
  have hne : Module.finrank K K⟮w⟯ ≠ 1 := fun hr => h (hmem.2 (hone.1 hr))
  let q : K[X] := X^2-C (algebraMap ℚ K d)
  have hd : q.natDegree = 2 := by dsimp [q]; compute_degree!
  have hq : q ≠ 0 := by intro h; simp [h] at hd
  have hz : aeval w q = 0 := by
    simp [q,hw,IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure ℚ)]
  have hi := (show IsAlgebraic K w from ⟨q,hq,hz⟩).isIntegral
  have hle := natDegree_le_of_dvd (minpoly.dvd K w hz) hq
  have hp := minpoly.natDegree_pos hi
  rw [IntermediateField.adjoin.finrank hi] at hne ⊢
  omega


section
open CategoryTheory ContinuousCohomology TopRep

theorem shaRestrictionNaturality.{u} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y : TopRep ℤ G} (φ : H →ₜ* G) (f : X ⟶ Y) (n : ℕ) :
    CategoryStruct.comp (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) Y)) n) =
      CategoryStruct.comp (ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) n)
        (ContinuousCohomology.map (X := res (φ : H →* G) X) (Y := res (φ : H →* G) Y) (ContinuousMonoidHom.id H) ((resFunctor (φ : H →* G)).map f) n) := by
  have h₁ := ContinuousCohomology.map_comp (X := X) (Y := Y) (Z := res φ.toMonoidHom Y)
    (ContinuousMonoidHom.id G) φ f (𝟙 _) n
  have h₂ := ContinuousCohomology.map_comp (X := X) (Y := res φ.toMonoidHom X)
    (Z := res φ.toMonoidHom Y) φ (ContinuousMonoidHom.id H) (𝟙 _)
      ((resFunctor φ.toMonoidHom).map f) n
  exact h₁.symm.trans h₂

theorem shaCoefficientComp.{u} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z : TopRep ℤ G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    CategoryStruct.comp (ContinuousCohomology.map (ContinuousMonoidHom.id G) f n)
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) (CategoryStruct.comp f g) n := by
  exact (ContinuousCohomology.map_comp (X := X) (Y := Y) (Z := Z)
    (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g n).symm

theorem shaMapsLocalZero.{u} {K : Type u} [Field K] {V : Type u}
    (k : V → Type u) [∀ v, Field (k v)] [∀ v, Algebra K (k v)]
    {A B : TopRep ℤ (Field.absoluteGaloisGroup K)} (f : A ⟶ B)
    {n : ℕ} {x : continuousCohomology n A} (hx : x ∈ tateShafarevich k A n) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) f n).hom x ∈ tateShafarevich k B n := by
  rw [mem_tateShafarevich] at hx ⊢
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (k v))
  have h := congrArg (fun g => TopModuleCat.Hom.hom g x) (shaRestrictionNaturality φ f n)
  let L := (ContinuousCohomology.map (X := res φ.toMonoidHom A) (Y := res φ.toMonoidHom B)
    (ContinuousMonoidHom.id _) ((resFunctor φ.toMonoidHom).map f) n).hom
  exact h.trans ((congrArg L (hx v)).trans L.map_zero)

theorem shaEquivNonempty.{u} {K : Type u} [Field K] [NumberField K]
    {E F : WeierstrassCurve.Affine K} (e : E.galoisRepresentation ≅ F.galoisRepresentation) :
    Nonempty (E.tateShafarevich ≃+ F.tateShafarevich) := by
  let shaMap {E F : WeierstrassCurve.Affine K} (f : E.galoisRepresentation ⟶ F.galoisRepresentation) :
      E.tateShafarevich →+ F.tateShafarevich :=
    ((ContinuousCohomology.map (X := E.galoisRepresentation) (Y := F.galoisRepresentation) (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) f 1).hom.toAddMonoidHom.comp
      E.tateShafarevich.subtype).codRestrict _ fun x =>
      ⟨shaMapsLocalZero (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
         (n := 1) (x := x.val) (fun v : NumberField.InfinitePlace K ↦ v.Completion) f x.property.1,
       shaMapsLocalZero (K := K) (A := E.galoisRepresentation) (B := F.galoisRepresentation)
         (n := 1) (x := x.val) (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) ↦ v.adicCompletion K) f x.property.2⟩
  refine ⟨{
    __ := shaMap (E := E) (F := F) e.hom
    invFun := shaMap (E := F) (F := E) e.inv
    left_inv x := by
      apply Subtype.ext
      let R := E.galoisRepresentation
      have eq := (shaCoefficientComp e.hom e.inv 1).trans
        ((congrArg (fun g : R ⟶ R => ContinuousCohomology.map (X := R) (Y := R)
          (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) g 1) e.hom_inv_id).trans
          (ContinuousCohomology.map_id R 1))
      exact congrArg (fun g => TopModuleCat.Hom.hom g x.val) eq
    right_inv x := by
      apply Subtype.ext
      let R := F.galoisRepresentation
      have eq := (shaCoefficientComp e.inv e.hom 1).trans
        ((congrArg (fun g : R ⟶ R => ContinuousCohomology.map (X := R) (Y := R)
          (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) g 1) e.inv_hom_id).trans
          (ContinuousCohomology.map_id R 1))
      exact congrArg (fun g => TopModuleCat.Hom.hom g x.val) eq }⟩


-- Coordinate computations adapted from Michael Stoll (Apache-2.0) via the merged weakBSD.R1.H1 proof by nijv.
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

set_option maxHeartbeats 1500000 in
theorem geometric_variableChange_equiv {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (C : VariableChange F) [W.IsElliptic] :
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point,
      ∀ (x y : F) (h : (C • W).toAffine.Nonsingular x y),
      ∃ h' : W.toAffine.Nonsingular ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t),
      e (.some x y h) = .some _ _ h' := by
  have variableChange_negY (x y : F) :
      W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
    simp [negY, variableChange_a₁, variableChange_a₃]
    field


  have variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
      (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
      ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
        (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
          ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    intro ⟨hX, hY⟩
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    subst hx
    rw [variableChange_negY] at hY
    exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

  have variableChange_addX (x₁ x₂ ℓ : F) :
      W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
    simp [addX, variableChange_a₁, variableChange_a₂]
    field

  have variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
      W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
          + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
    simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
    field

  have variableChange_addY (x₁ x₂ y₁ ℓ : F) :
      W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
        = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
          + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
    simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

  have variableChange_slope {x₁ x₂ y₁ y₂ : F}
      (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
      (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
      W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
          ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
        = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rcases eq_or_ne x₁ x₂ with rfl | hx
    · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
      obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
      have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
          ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
              ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
        rw [variableChange_negY]
        exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
      rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
        ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
        div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
      simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
      field
    · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
        simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
      rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
      have h1 := sub_ne_zero.mpr hΦx
      have h2 := sub_ne_zero.mpr hx
      field


  have variableChange_equation (x y : F) :
      W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
        ↔ (C • W).toAffine.Equation x y := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

  let f : (C • W).toAffine.Point → W.toAffine.Point
    | .zero => .zero
    | .some x y h => .some ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)
        (equation_iff_nonsingular.mp
          ((variableChange_equation x y).mpr (equation_iff_nonsingular.mpr h)))
  have f0 : f 0 = 0 := rfl
  have fs {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
      f (.some x y h) = .some ((C.u : F)^2*x+C.r) ((C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t)
        (equation_iff_nonsingular.mp
          ((variableChange_equation x y).mpr (equation_iff_nonsingular.mpr h))) := rfl
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have eq_some (V : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
      {h₁ : V.toAffine.Nonsingular x₁ y₁} {h₂ : V.toAffine.Nonsingular x₂ y₂} :
      (some x₁ y₁ h₁ : V.toAffine.Point) = some x₂ y₂ h₂ := by subst hx hy; rfl
  have injF : Function.Injective f := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · rw [fs h₁, fs h₂] at h
      injection h with hX hY
      have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
      exact eq_some (C • W) hx
        (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F)^2 * C.s * hx))
  have surF : Function.Surjective f := by
    rintro (_ | ⟨X,Y,h⟩)
    · exact ⟨0, f0⟩
    · let x := (X-C.r)/(C.u : F)^2
      let y := (Y-((C.u : F)^2*C.s*x+C.t))/(C.u : F)^3
      have hx : (C.u : F)^2*x+C.r = X := by dsimp [x]; field
      have hy : (C.u : F)^3*y+(C.u : F)^2*C.s*x+C.t = Y := by dsimp only [y]; field
      have eq' : (C • W).toAffine.Equation x y := (variableChange_equation x y).mp <|
        hx ▸ hy ▸ (equation_iff_nonsingular.mpr h)
      exact ⟨.some x y (equation_iff_nonsingular.mp eq'), eq_some W hx hy⟩
  let g : (C • W).toAffine.Point →+ W.toAffine.Point := {
    toFun := f
    map_zero' := f0
    map_add' := by
      rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
      any_goals rfl
      simp only [fs]
      have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
      have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · rw [add_of_Y_eq hxy.1 hxy.2, f0]
        refine (add_of_Y_eq ?_ ?_).symm
        · rw [hxy.1]
        · rw [variableChange_negY, hxy.2, hxy.1]
      · rw [add_some hxy, add_some (variableChange_negY_ne hxy)]
        simp only [f, variableChange_slope e₁ e₂ hxy, variableChange_addX, variableChange_addY] }
  exact ⟨AddEquiv.ofBijective g ⟨injF,surF⟩, fun x y h ↦ ⟨_,fs h⟩⟩

open scoped Classical
open WeierstrassCurve WeierstrassCurve.Affine CategoryTheory

theorem galois_iso_of_coordinate_equiv {F : Type} [Field F] (W : WeierstrassCurve.Affine F) (v : VariableChange F)
    (e : ((v • W).baseChange (AlgebraicClosure F)).Point ≃+
      (W.baseChange (AlgebraicClosure F)).Point)
    (hcoord : ∀ (x y : AlgebraicClosure F)
      (h : ((v • W).baseChange (AlgebraicClosure F)).Nonsingular x y),
      ∃ hxy, e (.some x y h) = .some
        (((algebraMap F (AlgebraicClosure F)) v.u.val) ^ 2 * x + algebraMap F (AlgebraicClosure F) v.r)
        (((algebraMap F (AlgebraicClosure F)) v.u.val) ^ 3 * y + ((algebraMap F (AlgebraicClosure F)) v.u.val) ^ 2 * ((algebraMap F (AlgebraicClosure F)) v.s) * x + algebraMap F (AlgebraicClosure F) v.t) hxy) :
    Nonempty ((v • W).galoisRepresentation ≅ W.galoisRepresentation) := by
  have comm (σ : Field.absoluteGaloisGroup F) (Q : ((v • W).baseChange (AlgebraicClosure F)).Point) :
      e (Point.map (W' := v • W) σ.toAlgHom Q) = Point.map (W' := W) σ.toAlgHom (e Q) := by
    cases Q with
    | zero =>
      change e 0 = Point.map (W' := W) σ.toAlgHom (e 0)
      simp
    | some x y h =>
      obtain ⟨hp, hpoint⟩ := hcoord x y h
      rw [Point.map_some, hpoint, Point.map_some]
      obtain ⟨_, he⟩ := hcoord _ _ _
      rw [he]
      simp
  let A := (v • W).galoisRepresentation
  let B := W.galoisRepresentation
  let ee : A ≃+ B := e
  have hcomm (σ : Field.absoluteGaloisGroup F) (x : A) :
      ee (A.ρ σ x) = B.ρ σ (ee x) := comm σ x
  have hcomm' (σ : Field.absoluteGaloisGroup F) (x : B) :
      ee.symm (B.ρ σ x) = A.ρ σ (ee.symm x) := by
    apply ee.injective
    rw [ee.apply_symm_apply, hcomm, ee.apply_symm_apply]
  let : DiscreteTopology A := ⟨rfl⟩
  let : DiscreteTopology B := ⟨rfl⟩
  let f : A ⟶ B := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup F)) (X := A) (Y := B) {
    toContinuousLinearMap := ⟨ee.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm σ) }
  let g : B ⟶ A := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup F)) (X := B) (Y := A) {
    toContinuousLinearMap := ⟨ee.symm.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm' σ) }
  exact ⟨{ hom := f, inv := g
           hom_inv_id := by ext x; exact ee.symm_apply_apply x
           inv_hom_id := by ext x; exact ee.apply_symm_apply x }⟩


theorem galois_iso_variableChange {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (v : WeierstrassCurve.VariableChange F) :
    Nonempty ((v • W).galoisRepresentation ≅ W.galoisRepresentation) := by
  let φ := algebraMap F (AlgebraicClosure F)
  let Wa := W.baseChange (AlgebraicClosure F)
  let va := v.map φ
  let : Wa.IsElliptic := inferInstanceAs (W.map φ).IsElliptic
  obtain ⟨e, hcoord⟩ := geometric_variableChange_equiv Wa va
  have hbc : va • Wa = (v • W).baseChange (AlgebraicClosure F) :=
    W.map_variableChange v φ
  have exists_coordinate_equiv :
      ∃ e' : ((v • W).baseChange (AlgebraicClosure F)).Point ≃+
        (W.baseChange (AlgebraicClosure F)).Point,
        ∀ (x y : AlgebraicClosure F)
          (h : ((v • W).baseChange (AlgebraicClosure F)).Nonsingular x y),
          ∃ hxy, e' (.some x y h) = .some
            (((algebraMap F (AlgebraicClosure F)) v.u.val) ^ 2 * x + algebraMap F (AlgebraicClosure F) v.r)
            (((algebraMap F (AlgebraicClosure F)) v.u.val) ^ 3 * y + ((algebraMap F (AlgebraicClosure F)) v.u.val) ^ 2 * ((algebraMap F (AlgebraicClosure F)) v.s) * x + algebraMap F (AlgebraicClosure F) v.t) hxy := by
    rw [← hbc]
    refine ⟨e, ?_⟩
    intro x y h
    simpa [va, φ, VariableChange.map, Units.coe_map] using hcoord x y h
  obtain ⟨e', h'⟩ := exists_coordinate_equiv
  exact galois_iso_of_coordinate_equiv W v e' h'


end

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

/-- Completing the square and translating a two-torsion root to zero
gives the equation y²=x(x−(s−r))(x−(t−r)). All coordinates lie in F. -/
theorem split_model {F : Type*} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (r s t : F) (h : W.twoTorsionPolynomial.roots = {r,s,t}) :
    ∃ v : WeierstrassCurve.VariableChange F, v • W =
      (⟨0,2*r-s-t,0,(s-r)*(t-r),0⟩ : WeierstrassCurve F) := by
  let P := W.twoTorsionPolynomial
  have hp : P.a ≠ 0 := by norm_num [P,WeierstrassCurve.twoTorsionPolynomial]
  have hr : (Cubic.map (RingHom.id F) P).roots = {r,s,t} := by
    rw [show Cubic.map (RingHom.id F) P = P by cases P; rfl]
    exact h
  have hb := Cubic.b_eq_three_roots hp hr
  have hc := Cubic.c_eq_three_roots hp hr
  have hd := Cubic.d_eq_three_roots hp hr
  simp only [RingHom.id_apply,P,WeierstrassCurve.twoTorsionPolynomial,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆] at hb hc hd
  let v : WeierstrassCurve.VariableChange F := ⟨1,r,-W.a₁/2,-(W.a₁*r+W.a₃)/2⟩
  refine ⟨v,?_⟩
  apply WeierstrassCurve.ext
  · simp [variableChange_a₁,v]; ring
  · simp [variableChange_a₂,v]; linear_combination hb/4
  · simp [variableChange_a₃,v]; ring
  · simp [variableChange_a₄,v]; linear_combination hc/4+r*hb/2
  · simp [variableChange_a₆,v]; linear_combination hd/4+r*hc/4+r^2*hb/4

/-- The arithmetic input only concerns the full two-division fields of the
degree-one and degree-three base changes. The square root specifies the
minimal compositum for every base field with a nonzero point of order two. -/
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
      (w : AlgebraicClosure ℚ), w^2 = algebraMap ℚ (AlgebraicClosure ℚ) E.Δ →
    ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L],
      L = K ⊔ ℚ⟮w⟯ →
      ∀ r s t : L, (E.baseChange L).twoTorsionPolynomial.roots = {r,s,t} →
        let W : WeierstrassCurve.Affine L := ⟨0,2*r-s-t,0,(s-r)*(t-r),0⟩
        {y : W.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • y = 0}.Finite

/-- Quadratic descent requires only a homomorphism with finite kernel.
The usual restriction is a candidate. Its kernel is killed by two via
restriction and corestriction, and the first dyadic layer over a number
field is finite by weak descent. -/
def H2 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L],
    K ≤ L → K.relfinrank L = 2 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ r : (E.baseChange K).tateShafarevich →+ (E.baseChange L).tateShafarevich,
        (r.ker : Set (E.baseChange K).tateShafarevich).Finite

/-- A standard transfer identity and the finiteness of the first layer
suffice for the kernel condition, also when the extension degree is two. -/
theorem finite_kernel_of_doubling {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (hgf : ∀ x, g (f x) = (2:ℕ) • x)
    (h₂ : {x : A | (2:ℕ) • x = 0}.Finite) : (f.ker : Set A).Finite := by
  apply h₂.subset
  intro x hx
  change f x = 0 at hx
  change (2:ℕ) • x = 0
  rw [← hgf,hx,map_zero]

private theorem finite_primary_of_finite_kernel {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hk : (f.ker : Set A).Finite)
    (hb : {y : B | ∃ n : ℕ, (2^n : ℕ) • y = 0}.Finite) :
    {x : A | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite := by
  apply Set.Finite.of_finite_fibers f
  · apply hb.subset
    rintro _ ⟨x,⟨n,hn⟩,rfl⟩
    exact ⟨n,by rw [← map_nsmul,hn,map_zero]⟩
  · rintro _ ⟨x,_,rfl⟩
    apply (hk.image (fun z => z+x)).subset
    rintro y ⟨_,hy⟩
    have he : f y = f x := hy
    exact ⟨y-x,show f (y-x) = 0 by rw [map_sub,he,sub_self],sub_add_cancel ..⟩

/-- Transfer the arithmetic bound from the explicit split model through the
isomorphism of Galois representations and the induced isomorphism on Sha. -/
private theorem split_field_primary (h : H1)
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (hd : Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (w : AlgebraicClosure ℚ)
    (hw : w^2 = algebraMap ℚ (AlgebraicClosure ℚ) E.Δ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L]
    (he : L = K ⊔ ℚ⟮w⟯) (hs : (E.twoTorsionPolynomial.toPoly.map (algebraMap ℚ L)).Splits) :
    {y : (E.baseChange L).tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • y = 0}.Finite := by
  let W := E.baseChange L
  let : W.IsElliptic := inferInstanceAs (E.map (algebraMap ℚ L)).IsElliptic
  have hp : E.twoTorsionPolynomial.a ≠ 0 := by norm_num [WeierstrassCurve.twoTorsionPolynomial]
  obtain ⟨r,s,t,hrt⟩ := (Cubic.splits_iff_roots_eq_three hp).1 hs
  have hpoly : W.twoTorsionPolynomial = Cubic.map (algebraMap ℚ L) E.twoTorsionPolynomial := by
    change (E.map (algebraMap ℚ L)).twoTorsionPolynomial = _
    simp [WeierstrassCurve.twoTorsionPolynomial,Cubic.map]
  have hroots' : W.twoTorsionPolynomial.roots = {r,s,t} := by rwa [hpoly]
  obtain ⟨v,hv⟩ := split_model W r s t hroots'
  have hsmall := h K hd E w hw L he r s t hroots'
  let V : WeierstrassCurve.Affine L := ⟨0,2*r-s-t,0,(s-r)*(t-r),0⟩
  change {y : V.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • y = 0}.Finite at hsmall
  rw [show V = v • W from hv.symm] at hsmall
  obtain ⟨g⟩ := galois_iso_variableChange W v
  obtain ⟨e⟩ := shaEquivNonempty g
  apply finite_primary_of_finite_kernel e.symm.toAddMonoidHom _ hsmall
  exact (Set.finite_singleton 0).subset (fun x hx => by
    change e.symm x = 0 at hx
    exact e.symm.injective (hx.trans e.symm.map_zero.symm))

private theorem relrank_square_root (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (w : AlgebraicClosure ℚ) :
    K.relfinrank (K ⊔ ℚ⟮w⟯) = Module.finrank K K⟮w⟯ := by
  have hle : K ≤ K ⊔ ℚ⟮w⟯ := le_sup_left
  have he : extendScalars hle = K⟮w⟯ := by
    apply restrictScalars_injective ℚ
    change K ⊔ ℚ⟮w⟯ = (K⟮w⟯).restrictScalars ℚ
    exact (restrictScalars_adjoin_eq_sup ℚ K {w}).symm
  rw [relfinrank_eq_finrank_of_le hle,he]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1.H1 := by
  intro hsplit hcompare K inst hdim E einst ht
  classical
  have hodd : Odd (Module.finrank ℚ K) := by rcases hdim with h|h <;> rw [h] <;> decide
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ (AlgebraicClosure ℚ) E.Δ) (by decide : 0 < 2)
  let L := K ⊔ ℚ⟮w⟯
  have hle : K ≤ L := le_sup_left
  have hs := (splitting_compositum E K ht w hw L hle).2 le_rfl
  by_cases h : IsSquare E.Δ
  · have hm := (square_iff_mem E.Δ w hw K).1 ((rational_square_iff K hodd _).2 h)
    have he : L = K := sup_eq_left.2 (adjoin_simple_le_iff.2 hm)
    rw [he] at hs
    exact split_field_primary hsplit K hdim E w hw K he.symm hs
  · have hrel : K.relfinrank L = 2 :=
      (relrank_square_root K w).trans ((relative_degree E.Δ w hw K hodd).2 h)
    have hdeg := IntermediateField.finrank_bot_mul_relfinrank hle
    rw [hrel] at hdeg
    let : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by
      have := Module.finrank_pos (R := ℚ) (M := K)
      omega)
    let : NumberField L := NumberField.of_module_finite ℚ L
    obtain ⟨r,hr⟩ := hcompare K L hle hrel E
    exact finite_primary_of_finite_kernel r hr (split_field_primary hsplit K hdim E w hw L rfl hs)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2
