import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4
import Mathlib

/-!
The two-descent methods for a cubic with no rational root and for an elliptic
curve with a rational two-isogeny use different arithmetic descriptions.
The growth comparison is preserved by rational changes of coordinates, so
both branches may use integral equations adapted to their descent method.
-/
-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2
-- Credit: @perturbedmuffin

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2

-- Coordinate, cohomology, normalization, and coefficient lemmas are reused from #124436.
-- The point-coordinate calculations there adapt Michael Stoll through the
-- merged R1.H1 proof by nijv.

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

theorem galois_iso_of_coordinate_equiv (W : WeierstrassCurve.Affine ℚ) (v : VariableChange ℚ)
    (e : ((v • W).baseChange (AlgebraicClosure ℚ)).Point ≃+
      (W.baseChange (AlgebraicClosure ℚ)).Point)
    (hcoord : ∀ (x y : AlgebraicClosure ℚ)
      (h : ((v • W).baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
      ∃ hxy, e (.some x y h) = .some
        ((v.u.val : ℚ) ^ 2 * x + v.r)
        ((v.u.val : ℚ) ^ 3 * y + (v.u.val : ℚ) ^ 2 * (v.s : ℚ) * x + v.t) hxy) :
    Nonempty ((v • W).galoisRepresentation ≅ W.galoisRepresentation) := by
  have comm (σ : Field.absoluteGaloisGroup ℚ) (Q : ((v • W).baseChange (AlgebraicClosure ℚ)).Point) :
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
  have hcomm (σ : Field.absoluteGaloisGroup ℚ) (x : A) :
      ee (A.ρ σ x) = B.ρ σ (ee x) := comm σ x
  have hcomm' (σ : Field.absoluteGaloisGroup ℚ) (x : B) :
      ee.symm (B.ρ σ x) = A.ρ σ (ee.symm x) := by
    apply ee.injective
    rw [ee.apply_symm_apply, hcomm, ee.apply_symm_apply]
  let : DiscreteTopology A := ⟨rfl⟩
  let : DiscreteTopology B := ⟨rfl⟩
  let f : A ⟶ B := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ)) (X := A) (Y := B) {
    toContinuousLinearMap := ⟨ee.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm σ) }
  let g : B ⟶ A := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ)) (X := B) (Y := A) {
    toContinuousLinearMap := ⟨ee.symm.toIntLinearEquiv.toLinearMap, continuous_of_discreteTopology⟩
    isIntertwining' := fun σ => ContinuousLinearMap.ext (hcomm' σ) }
  exact ⟨{ hom := f, inv := g
           hom_inv_id := by ext x; exact ee.symm_apply_apply x
           inv_hom_id := by ext x; exact ee.apply_symm_apply x }⟩

theorem galois_iso_variableChange (W : WeierstrassCurve.Affine ℚ)
    [W.IsElliptic] (v : WeierstrassCurve.VariableChange ℚ) :
    Nonempty ((v • W).galoisRepresentation ≅ W.galoisRepresentation) := by
  let φ := algebraMap ℚ (AlgebraicClosure ℚ)
  let Wa := W.baseChange (AlgebraicClosure ℚ)
  let va := v.map φ
  let : Wa.IsElliptic := inferInstanceAs (W.map φ).IsElliptic
  obtain ⟨e, hcoord⟩ := geometric_variableChange_equiv Wa va
  have hbc : va • Wa = (v • W).baseChange (AlgebraicClosure ℚ) :=
    W.map_variableChange v φ
  have exists_coordinate_equiv :
      ∃ e' : ((v • W).baseChange (AlgebraicClosure ℚ)).Point ≃+
        (W.baseChange (AlgebraicClosure ℚ)).Point,
        ∀ (x y : AlgebraicClosure ℚ)
          (h : ((v • W).baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
          ∃ hxy, e' (.some x y h) = .some
            ((v.u.val : ℚ) ^ 2 * x + v.r)
            ((v.u.val : ℚ) ^ 3 * y + (v.u.val : ℚ) ^ 2 * (v.s : ℚ) * x + v.t) hxy := by
    rw [← hbc]
    refine ⟨e, ?_⟩
    intro x y h
    simpa [va, φ, VariableChange.map, Units.coe_map] using hcoord x y h
  obtain ⟨e', h'⟩ := exists_coordinate_equiv
  exact galois_iso_of_coordinate_equiv W v e' h'

/- Coefficient isomorphisms induce isomorphisms on the locally trivial classes. -/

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

theorem sha_variableChange_nonempty (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
    (v : WeierstrassCurve.VariableChange ℚ) :
    Nonempty ((v • W).tateShafarevich ≃+ W.tateShafarevich) := by
  obtain ⟨i⟩ := galois_iso_variableChange W v
  exact shaEquivNonempty i
theorem card_quotient_nsmul_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (k : ℕ) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) k).range) =
      Nat.card (B ⧸ (nsmulAddMonoidHom (α := B) k).range) := by
  change (nsmulAddMonoidHom (α := A) k).range.index = (nsmulAddMonoidHom (α := B) k).range.index
  simpa only [AddEquiv.map_range_nsmulAddMonoidHom] using
    (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := A) k).range e).symm

theorem card_killed_nsmul_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (k : ℕ) :
    Nat.card {x : A // k • x = 0} = Nat.card {y : B // k • y = 0} := by
  apply Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro x
  change k • x = 0 ↔ k • e x = 0
  rw [← map_nsmul, ← e.map_zero]
  exact e.injective.eq_iff.symm

theorem descent_count_variableChange (W : WeierstrassCurve.Affine ℚ)
    [W.IsElliptic] (v : WeierstrassCurve.VariableChange ℚ) (n : ℕ) :
    let X (E : WeierstrassCurve.Affine ℚ) :=
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    X W = X (v • W) := by
  classical
  obtain ⟨p, _⟩ := geometric_variableChange_equiv W v
  obtain ⟨s⟩ := sha_variableChange_nonempty W v
  exact (congrArg₂ Nat.mul (card_quotient_nsmul_equiv p (2^n))
    (card_killed_nsmul_equiv s (2^n))).symm


theorem weighted_integral_pair (a b : ℚ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (A B : ℤ) (u : ℚˣ), a = (u:ℚ)^4*A ∧ b = (u:ℚ)^6*B ∧
      ∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B) := by
  classical
  let P (n : ℕ) := ∃ (A B : ℤ) (u : ℚˣ), A.natAbs+B.natAbs = n ∧
    a = (u:ℚ)^4*A ∧ b = (u:ℚ)^6*B
  have hda : (a.den:ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hdb : (b.den:ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  let A := a.num * (a.den:ℤ)^3 * (b.den:ℤ)^4
  let B := b.num * (b.den:ℤ)^5 * (a.den:ℤ)^6
  let v := (Units.mk0 ((a.den:ℚ)*b.den) (mul_ne_zero hda hdb))⁻¹
  have hP : ∃ n, P n := by
    refine ⟨_, A,B,v,rfl,?_,?_⟩
    · calc a = (a.num:ℚ)/a.den := a.num_div_den.symm
           _ = _ := by dsimp [v,A]; push_cast; field_simp; simp only [Units.val_mk0]; ring
    · calc b = (b.num:ℚ)/b.den := b.num_div_den.symm
           _ = _ := by dsimp [v,B]; push_cast; field_simp; simp only [Units.val_mk0]; ring
  obtain ⟨A₀,B₀,u,hs,ha,hb⟩ := Nat.find_spec hP
  refine ⟨A₀,B₀,u,ha,hb,?_⟩
  rintro m hm ⟨⟨A',hA⟩,⟨B',hB⟩⟩
  have hm0 : (m:ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let w := u * Units.mk0 (m:ℚ) hm0
  have hP' : P (A'.natAbs+B'.natAbs) := by
    refine ⟨A',B',w,rfl,?_,?_⟩
    · simp [ha,hA,w,mul_pow,mul_assoc]
    · simp [hb,hB,w,mul_pow,mul_assoc]
  have hmin := Nat.find_min' hP hP'
  rw [← hs,hA,hB,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
    Int.natAbs_natCast] at hmin
  have hpos : 0 < A'.natAbs+B'.natAbs := by
    by_contra! H
    have hA' : A' = 0 := Int.natAbs_eq_zero.1 (by omega)
    have hB' : B' = 0 := Int.natAbs_eq_zero.1 (by omega)
    simp [hA,hB,hA',hB'] at ha hb
    exact hab.elim (fun H => H ha) (fun H => H hb)
  have hm4 : 1 < m^4 := one_lt_pow₀ (show 1 < m by omega) (by decide)
  have HA := Nat.mul_le_mul_right A'.natAbs hm4
  have hm6 : 1 < m^6 := one_lt_pow₀ (show 1 < m by omega) (by decide)
  have HB := Nat.mul_le_mul_right B'.natAbs hm6
  omega

theorem reduced_integral_short_model (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic] :
    ∃ (A B : ℤ) (v : WeierstrassCurve.VariableChange ℚ),
      W = v • (⟨0,0,0,(A:ℚ),(B:ℚ)⟩ : WeierstrassCurve.Affine ℚ) ∧
      4*A^3+27*B^2 ≠ 0 ∧
      ∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B) := by
  obtain ⟨t, ht⟩ := W.exists_variableChange_isShortNF
  let V := t • W
  have hv : V = (⟨0,0,0,V.a₄,V.a₆⟩ : WeierstrassCurve ℚ) :=
    WeierstrassCurve.ext V.a₁_of_isShortNF V.a₂_of_isShortNF V.a₃_of_isShortNF rfl rfl
  have hdisc : V.Δ ≠ 0 := V.Δ'.ne_zero
  rw [V.Δ_of_isShortNF] at hdisc
  have hpair : V.a₄ ≠ 0 ∨ V.a₆ ≠ 0 := by
    by_contra! H
    simp [H.1,H.2] at hdisc
  obtain ⟨A,B,u,hA,hB,hr⟩ := weighted_integral_pair V.a₄ V.a₆ hpair
  let s : WeierstrassCurve.VariableChange ℚ := ⟨u⁻¹,0,0,0⟩
  have hs : V = s • (⟨0,0,0,(A:ℚ),(B:ℚ)⟩ : WeierstrassCurve.Affine ℚ) := by
    calc V = _ := hv
         _ = _ := by ext <;> simp [s,WeierstrassCurve.variableChange_def,hA,hB]
  refine ⟨A,B,t⁻¹*s,?_,?_,hr⟩
  · rw [mul_smul,← hs]
    exact (inv_smul_smul t W).symm
  · intro hz
    have hz' : 4*(A:ℚ)^3+27*(B:ℚ)^2 = 0 := by exact_mod_cast hz
    apply hdisc
    rw [hA,hB]
    linear_combination -16*(u:ℚ)^12 * hz'


open IsDedekindDomain NumberField
theorem global_LFunction_of_local_polynomials {E F : WeierstrassCurve ℚ}
    (h : ∀ p : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (p.adicCompletion ℚ)).localPolynomial (p.adicCompletionIntegers ℚ) =
      (F.baseChange (p.adicCompletion ℚ)).localPolynomial (p.adicCompletionIntegers ℚ)) :
    E.LFunction = F.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [h p]

/- Reduction type for minimal models of isomorphic elliptic curves. -/
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

section
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem minimal_discr_max {E : WeierstrassCurve K} [IsMinimal R E] (v : VariableChange K)
    [IsIntegral R (v • E)] :
    valuation_Δ_aux R (v • E) ≤ valuation_Δ_aux R E := by
  by_contra! h
  have hm := (IsMinimal.val_Δ_maximal (R := R) (W := E)).2
  have hv := hm (show IsIntegral R (v • E) from inferInstance)
  simp only [one_smul] at hv
  exact (not_le_of_gt h) (hv h.le)

theorem minimal_discr_invariant {E : WeierstrassCurve K} (v : VariableChange K)
    [IsMinimal R E] [IsMinimal R (v • E)] :
    valuation K (maximalIdeal R) (v • E).Δ = valuation K (maximalIdeal R) E.Δ := by
  let : IsIntegral R (v⁻¹ • (v • E)) := by simpa using (inferInstance : IsIntegral R E)
  have h₁ := minimal_discr_max R (E := E) v
  have h₂ := minimal_discr_max R (E := v • E) v⁻¹
  simp only [inv_smul_smul] at h₂
  have h := congrArg Subtype.val (le_antisymm h₁ h₂)
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using h

theorem minimal_c4_invariant {E : WeierstrassCurve K} [E.IsElliptic] (v : VariableChange K)
    [IsMinimal R E] [IsMinimal R (v • E)] :
    valuation K (maximalIdeal R) (v • E).c₄ = valuation K (maximalIdeal R) E.c₄ := by
  let w := valuation K (maximalIdeal R)
  have h := minimal_discr_invariant R (E := E) v
  change w (v • E).Δ = w E.Δ at h
  rw [variableChange_Δ, map_mul, map_pow] at h
  have hΔ : w E.Δ ≠ 0 := (map_ne_zero w).mpr E.isUnit_Δ.ne_zero
  have hp : w (↑v.u⁻¹ : K) ^ 12 = 1 :=
    mul_right_cancel₀ hΔ (h.trans (one_mul _).symm)
  have hunit := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  change w (v • E).c₄ = w E.c₄
  rw [variableChange_c₄, map_mul, map_pow, hunit, one_pow, one_mul]

theorem minimal_branches_invariant {E : WeierstrassCurve K} [E.IsElliptic] (v : VariableChange K)
    [m₁ : IsMinimal R E] [m₂ : IsMinimal R (v • E)] :
    ((v • E).HasGoodReduction R ↔ E.HasGoodReduction R) ∧
    ((v • E).HasMultiplicativeReduction R ↔ E.HasMultiplicativeReduction R) ∧
    ((v • E).HasAdditiveReduction R ↔ E.HasAdditiveReduction R) := by
  simp only [hasGoodReduction_iff, hasMultiplicativeReduction_iff, hasAdditiveReduction_iff,
    minimal_discr_invariant R v, minimal_c4_invariant R v, m₁, m₂, true_and, iff_self,
    and_self]

theorem chosen_models_reduction_branches {E : WeierstrassCurve K} [E.IsElliptic]
    (v : VariableChange K) :
    (((v • E).minimal R).HasGoodReduction R ↔ (E.minimal R).HasGoodReduction R) ∧
    (((v • E).minimal R).HasMultiplicativeReduction R ↔
      (E.minimal R).HasMultiplicativeReduction R) ∧
    (((v • E).minimal R).HasAdditiveReduction R ↔ (E.minimal R).HasAdditiveReduction R) := by
  let c : VariableChange K := ((v • E).exists_isMinimal R).choose * v *
    (E.exists_isMinimal R).choose⁻¹
  have heq : c • (E.minimal R) = (v • E).minimal R := by
    simp [c, minimal, mul_smul]
  let : (E.minimal R).IsElliptic := by
    change ((E.exists_isMinimal R).choose • E).IsElliptic
    infer_instance
  let : IsMinimal R (c • E.minimal R) := heq.symm ▸ inferInstance
  simpa only [heq] using minimal_branches_invariant R (E := E.minimal R) c

theorem localPolynomial_of_residue_comparisons {E : WeierstrassCurve K} [E.IsElliptic]
    (v : VariableChange K)
    (good : (E.minimal R).HasGoodReduction R →
      Nat.card (((v • E).minimal R).reduction R).toAffine.Point =
        Nat.card ((E.minimal R).reduction R).toAffine.Point)
    (split : (E.minimal R).HasMultiplicativeReduction R →
      (((v • E).minimal R).HasSplitMultiplicativeReduction R ↔
        (E.minimal R).HasSplitMultiplicativeReduction R)) :
    (v • E).localPolynomial R = E.localPolynomial R := by
  classical
  obtain ⟨hg, hm, _⟩ := chosen_models_reduction_branches R (E := E) v
  by_cases hgood : (E.minimal R).HasGoodReduction R
  · simp only [localPolynomial, hgood, hg.mpr hgood, if_true, good hgood]
  · by_cases hmul : (E.minimal R).HasMultiplicativeReduction R
    · simp only [localPolynomial, hg, hm, hgood, hmul, split hmul, if_false, if_true]
    · have hs : ¬ (E.minimal R).HasSplitMultiplicativeReduction R :=
        fun h => hmul h.toHasMultiplicativeReduction
      have ht : ¬ ((v • E).minimal R).HasSplitMultiplicativeReduction R :=
        fun h => hmul (hm.mp h.toHasMultiplicativeReduction)
      simp only [localPolynomial, hg, hm, hgood, hmul, hs, ht, if_false]

theorem minimal_change_lifts_unit {E : WeierstrassCurve K} [E.IsElliptic] (v : VariableChange K)
    [IsMinimal R E] [IsMinimal R (v • E)] :
    ∃ u : Rˣ, Units.map (algebraMap R K) u = v.u := by
  let w := valuation K (maximalIdeal R)
  have h := minimal_discr_invariant R (E := E) v
  change w (v • E).Δ = w E.Δ at h
  rw [variableChange_Δ, map_mul, map_pow] at h
  have hΔ : w E.Δ ≠ 0 := (map_ne_zero w).mpr E.isUnit_Δ.ne_zero
  have hp : w (↑v.u⁻¹ : K) ^ 12 = 1 :=
    mul_right_cancel₀ hΔ (h.trans (one_mul _).symm)
  have hunit := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  rw [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at hunit
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_valuation_eq
    (A := R) (1 : K) (v.u : K) ((map_one w).trans hunit.symm)
  refine ⟨u, Units.ext ?_⟩
  change algebraMap R K (u : R) = (v.u : K)
  simpa only [Units.smul_def, Algebra.smul_def, mul_one] using hu
end


open Polynomial WeierstrassCurve

theorem integral_variableChange_lift
    {R K : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (E F : WeierstrassCurve R) (v : VariableChange K) (u : Rˣ)
    (hu : Units.map (algebraMap R K) u = v.u)
    (h : v • E.map (algebraMap R K) = F.map (algebraMap R K)) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v := by
  let φ := algebraMap R K
  have hu' : φ (u:R) = (v.u:K) := congrArg Units.val hu
  have scale (n : ℕ) (a y : K) (he : y = ↑v.u⁻¹ ^ n * a) : (v.u:K)^n * y = a := by
    rw [he, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have b6 := scale 6 _ (φ F.b₆) (by
    rw [← F.map_b₆ φ, ← h, WeierstrassCurve.variableChange_b₆])
  have b8 := scale 8 _ (φ F.b₈) (by
    rw [← F.map_b₈ φ, ← h, WeierstrassCurve.variableChange_b₈])
  have a2 := scale 2 _ (φ F.a₂) (by
    rw [← F.map_a₂ φ, ← h, WeierstrassCurve.variableChange_a₂])
  have a6 := scale 6 _ (φ F.a₆) (by
    rw [← F.map_a₆ φ, ← h, WeierstrassCurve.variableChange_a₆])
  simp only [WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at b6 b8 a2 a6
  have hr : IsIntegral R v.r := by
    refine ⟨X^4 - C E.b₄ * X^2 - C (2 * E.b₆ + (u:R)^6 * F.b₆) * X
      - C (E.b₈ - (u:R)^8 * F.b₈), by monicity <;> norm_num, ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat]
    change v.r^4 - φ E.b₄ * v.r^2 - (2 * φ E.b₆ + φ (u:R)^6 * φ F.b₆) * v.r
      - (φ E.b₈ - φ (u:R)^8 * φ F.b₈) = 0
    rw [hu', b6, b8]
    ring
  obtain ⟨r, hr'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  have hs : IsIntegral R v.s := by
    refine ⟨X^2 + C E.a₁ * X - C (E.a₂ + 3 * r - (u:R)^2 * F.a₂), by monicity <;> norm_num, ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat]
    change v.s^2 + φ E.a₁ * v.s - (φ E.a₂ + 3 * φ r - φ (u:R)^2 * φ F.a₂) = 0
    rw [hr', hu', a2]
    ring
  have ht : IsIntegral R v.t := by
    refine ⟨X^2 + C (E.a₃ + r * E.a₁) * X -
      C (E.a₆ + r * E.a₄ + r^2 * E.a₂ + r^3 - (u:R)^6 * F.a₆), by monicity <;> norm_num, ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    change v.t^2 + (φ E.a₃ + φ r * φ E.a₁) * v.t -
      (φ E.a₆ + φ r * φ E.a₄ + φ r^2 * φ E.a₂ + φ r^3 - φ (u:R)^6 * φ F.a₆) = 0
    rw [hr', hu', a6]
    ring
  obtain ⟨s, hs'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs
  obtain ⟨t, ht'⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  exact ⟨⟨u,r,s,t⟩, VariableChange.ext hu hr' hs' ht'⟩



section
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WeierstrassCurve
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem lift_between_minimal_models (E : WeierstrassCurve K) [E.IsElliptic]
    (v : VariableChange K) :
    ∃ V : VariableChange R, (v • E).minimal R = V.map (algebraMap R K) • E.minimal R := by
  let a := (E.exists_isMinimal R).choose
  let b := ((v • E).exists_isMinimal R).choose
  let c := b * v * a⁻¹
  have he : (v • E).minimal R = c • E.minimal R := by
    change b • v • E = (b * v * a⁻¹) • a • E
    rw [mul_smul, inv_smul_smul, mul_smul]
  let : IsMinimal R (c • E.minimal R) := he ▸ inferInstance
  let : (E.minimal R).IsElliptic := by
    change (a • E).IsElliptic
    infer_instance
  obtain ⟨U, hU⟩ := minimal_change_lifts_unit R (E := E.minimal R) c
  have hcurve (W : WeierstrassCurve K) [IsIntegral R W] :
      (integralModel R W).map (algebraMap R K) = W := baseChange_integralModel_eq R W
  obtain ⟨V, hV⟩ := integral_variableChange_lift
    (integralModel R (E.minimal R)) (integralModel R ((v • E).minimal R)) c U hU
    (by rw [hcurve, hcurve]; exact he.symm)
  exact ⟨V, by simpa [hV] using he⟩
end

section
open WeierstrassCurve IsLocalRing
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] in
theorem integralModel_of_integral_change {W V : WeierstrassCurve K}
    [IsIntegral R W] [IsIntegral R V] (c : VariableChange R)
    (h : V = c.map (algebraMap R K) • W) :
    V.integralModel R = c • W.integralModel R := by
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
  change (V.integralModel R).map (algebraMap R K) = (c • W.integralModel R).map (algebraMap R K)
  rw [← map_variableChange]
  change (V.integralModel R)⁄K = c.map (algebraMap R K) • ((W.integralModel R)⁄K)
  exact (baseChange_integralModel_eq R V).trans <| h.trans <|
    congrArg (fun Z : WeierstrassCurve K ↦ c.map (algebraMap R K) • Z)
      (baseChange_integralModel_eq R W).symm

variable [IsDiscreteValuationRing R]

theorem reduction_of_integral_change {W V : WeierstrassCurve K}
    [IsMinimal R W] [IsMinimal R V] (c : VariableChange R)
    (h : V = c.map (algebraMap R K) • W) :
    V.reduction R = c.map (residue R) • W.reduction R := by
  rw [reduction, reduction, integralModel_of_integral_change c h, map_variableChange]

theorem card_good_reduction_of_integral_change {W V : WeierstrassCurve K}
    [IsMinimal R W] [IsMinimal R V] (c : VariableChange R)
    (h : V = c.map (algebraMap R K) • W) (hg : W.HasGoodReduction R) :
    Nat.card (V.reduction R).toAffine.Point = Nat.card (W.reduction R).toAffine.Point := by
  classical
  have : (W.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).1 hg
  rw [reduction_of_integral_change c h]
  obtain ⟨e,_⟩ := geometric_variableChange_equiv (W.reduction R) (c.map (residue R))
  exact Nat.card_congr e.toEquiv
end


/- The tangent quadratic commutes with a change of variables on a residue curve. -/
open Polynomial WeierstrassCurve

theorem tangent_polynomial_change {k : Type*} [Field k] (W : WeierstrassCurve k)
    (v : VariableChange k) :
    let P := fun (E : WeierstrassCurve k) =>
      C E.c₄ * X ^ 2 + C (E.a₁ * E.c₄) * X -
        C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)
    P (v • W) = C ((v.u⁻¹ : kˣ) : k)^6 * (P W).comp (C (v.u : k)*X + C v.s) := by
  intro P
  let a : k := v.u
  have ha : a ≠ 0 := v.u.ne_zero
  have h₂ : (v • W).c₄ = a⁻¹^6 * (W.c₄*a^2) := by
    rw [variableChange_c₄, Units.val_inv_eq_inv_val]
    change a⁻¹^4 * W.c₄ = _
    field_simp
  have h₁ : (v • W).a₁*(v • W).c₄ = a⁻¹^6 * (2*W.c₄*a*v.s+W.a₁*W.c₄*a) := by
    rw [variableChange_a₁, variableChange_c₄, Units.val_inv_eq_inv_val]
    change a⁻¹ * (W.a₁+2*v.s) * (a⁻¹^4*W.c₄) = _
    field_simp
    ring
  have h₀ : 54*(v • W).b₆-3*(v • W).b₂*(v • W).b₄+(v • W).a₂*(v • W).c₄ =
      a⁻¹^6 * (54*W.b₆-3*W.b₂*W.b₄+W.a₂*W.c₄-W.c₄*v.s^2-W.a₁*W.c₄*v.s) := by
    rw [variableChange_b₆, variableChange_b₂, variableChange_b₄, variableChange_a₂,
      variableChange_c₄, Units.val_inv_eq_inv_val]
    dsimp [a]
    field_simp
    unfold WeierstrassCurve.c₄
    ring
  change C (v • W).c₄ * X ^ 2 + C ((v • W).a₁ * (v • W).c₄) * X -
    C (54*(v • W).b₆-3*(v • W).b₂*(v • W).b₄+(v • W).a₂*(v • W).c₄) = _
  rw [h₀,h₁,h₂,Units.val_inv_eq_inv_val]
  simp only [P, sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_sub,
    map_add, map_pow, map_ofNat, ofNat_comp, a]
  ring

theorem tangent_splitting_invariant {k : Type*} [Field k] (W : WeierstrassCurve k)
    (v : VariableChange k) :
    let P := fun (E : WeierstrassCurve k) =>
      C E.c₄ * X ^ 2 + C (E.a₁ * E.c₄) * X -
        C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)
    (P (v • W)).Splits ↔ (P W).Splits := by
  intro P
  have h := tangent_polynomial_change W v
  change P (v • W) = _ at h
  rw [h]
  have hn : (C ((v.u⁻¹ : kˣ) : k) ^ 6 : k[X]) ≠ 0 := by simp
  have hd : (C (v.u : k) * X + C v.s).natDegree = 1 := natDegree_linear v.u.ne_zero
  simpa only [splits_mul_iff_right hn (Splits.C _ |>.pow 6)] using
    (splits_iff_comp_splits_of_natDegree_eq_one (f := P W) hd).symm

theorem reduced_tangent_criterion (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [IsMinimal R W] :
    let E := W.reduction R
    W.HasSplitMultiplicativeReduction R ↔ W.HasMultiplicativeReduction R ∧
      (C E.c₄ * X ^ 2 + C (E.a₁ * E.c₄) * X -
        C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄)).Splits := by
  intro E
  let I := W.integralModel R
  let f := algebraMap R (IsLocalRing.ResidueField R)
  have eq : (C I.c₄ * X ^ 2 + C (I.a₁*I.c₄)*X -
      C (54*I.b₆-3*I.b₂*I.b₄+I.a₂*I.c₄)).map f =
      C E.c₄ * X ^ 2 + C (E.a₁ * E.c₄) * X -
        C (54 * E.b₆ - 3 * E.b₂ * E.b₄ + E.a₂ * E.c₄) := by
    simp [E, I, f, reduction, IsLocalRing.ResidueField.algebraMap_eq]
    simp only [map_ofNat]
  constructor
  · intro h
    exact ⟨h.toHasMultiplicativeReduction,
      eq ▸ h.splitMultiplicativeReduction⟩
  · rintro ⟨h, hs⟩
    exact {toHasMultiplicativeReduction := h, splitMultiplicativeReduction := eq.symm ▸ hs}

theorem split_iff_of_reduction_change (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W F : WeierstrassCurve K) [IsMinimal R W] [IsMinimal R F]
    (hm : F.HasMultiplicativeReduction R ↔ W.HasMultiplicativeReduction R)
    (u : VariableChange (IsLocalRing.ResidueField R)) (hu : u • W.reduction R = F.reduction R) :
    F.HasSplitMultiplicativeReduction R ↔ W.HasSplitMultiplicativeReduction R := by
  have hW := reduced_tangent_criterion R W
  have hF := reduced_tangent_criterion R F
  dsimp only at hW hF
  rw [hW, hF, hm, ← hu]
  exact and_congr_right fun _ => tangent_splitting_invariant _ _

section
open WeierstrassCurve
theorem localPolynomial_variableChange (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (E : WeierstrassCurve K) [E.IsElliptic] (v : VariableChange K) :
    (v • E).localPolynomial R = E.localPolynomial R := by
  obtain ⟨c, hc⟩ := lift_between_minimal_models R E v
  apply localPolynomial_of_residue_comparisons R v
  · exact card_good_reduction_of_integral_change c hc
  · intro _
    exact split_iff_of_reduction_change R _ _ (chosen_models_reduction_branches R v).2.1
      (c.map (IsLocalRing.residue R)) (reduction_of_integral_change c hc).symm

theorem rational_LFunction_variableChange (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (v : VariableChange ℚ) : (v • E).LFunction = E.LFunction := by
  apply global_LFunction_of_local_polynomials
  intro p
  let φ := algebraMap ℚ (p.adicCompletion ℚ)
  change ((v • E).map φ).localPolynomial _ = (E.map φ).localPolynomial _
  calc
    _ = ((v.map φ) • (E.map φ)).localPolynomial (p.adicCompletionIntegers ℚ) :=
      congrArg (fun Z : WeierstrassCurve (p.adicCompletion ℚ) ↦ Z.localPolynomial (p.adicCompletionIntegers ℚ))
        (E.map_variableChange v φ).symm
    _ = _ := localPolynomial_variableChange _ _ _
end

/-- The growth comparison in the cubic-field descent family. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (a : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

/-- The growth comparison on models adapted to explicit rational two-isogeny descent. -/
def H2 : Prop :=
  ∀ a b : ℤ, b ≠ 0 → a ^ 2 ≠ 4 * b →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, a, 0, b, 0⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (a : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H2 := by
  intro noRoot twoTorsion E hE
  let X (W : WeierstrassCurve.Affine ℚ) (n : ℕ) :=
    Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range) *
      Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  let S (W : WeierstrassCurve.Affine ℚ) : Prop :=
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (a : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      ∃ M, ∀ n, M ≤ n → X W n ≠ 0 ∧ X W (n + 1) = 2 ^ a * X W n
  change S E
  have transport (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]
      (v : WeierstrassCurve.VariableChange ℚ) (hw : S W) : S (v • W) := by
    intro N hN f a hcoeff hvanish hnonzero
    have hX : X (v • W) = X W := funext fun n ↦ (descent_count_variableChange W v n).symm
    have hcoeff' (n : ℕ) (hn : 1 ≤ n) :
        (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ) := by
      rw [hcoeff n hn, rational_LFunction_variableChange W v]
    rw [hX]
    exact hw N f a hcoeff' hvanish hnonzero
  obtain ⟨A, B, v, hModel, hDisc, hPrimitive⟩ := reduced_integral_short_model E
  let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
  have hW : E = v • W := hModel
  have hBack : v⁻¹ • E = W := by rw [hW, inv_smul_smul]
  let : W.IsElliptic := hBack ▸ (inferInstance : (v⁻¹ • E).IsElliptic)
  rw [hW]
  apply transport W v
  by_cases hRoot : ∃ r : ℤ, r ^ 3 + A * r + B = 0
  · obtain ⟨r, hr⟩ := hRoot
    let a := 3 * r
    let b := 3 * r ^ 2 + A
    have hFactor : 4 * A ^ 3 + 27 * B ^ 2 = b ^ 2 * (4 * b - a ^ 2) := by
      have hB : B = -(r ^ 3 + A * r) := by linarith
      rw [hB]
      dsimp [a, b]
      ring
    have hb : b ≠ 0 := by
      intro h
      apply hDisc
      rw [hFactor, h]
      ring
    have ha : a ^ 2 ≠ 4 * b := by
      intro h
      apply hDisc
      rw [hFactor, h]
      ring
    let G : WeierstrassCurve.Affine ℚ := ⟨0, a, 0, b, 0⟩
    let w : WeierstrassCurve.VariableChange ℚ := ⟨1, r, 0, 0⟩
    have hrQ : (r : ℚ) ^ 3 + (A : ℚ) * (r : ℚ) + (B : ℚ) = 0 := by exact_mod_cast hr
    have hG : G = w • W := by
      ext <;> simp [G, W, w, a, b, WeierstrassCurve.variableChange_def] <;> linarith
    let : G.IsElliptic := hG.symm ▸ (inferInstance : (w • W).IsElliptic)
    have hMoved : S (w⁻¹ • G) := transport G w⁻¹ (twoTorsion a b hb ha)
    simpa only [hG, inv_smul_smul] using hMoved
  · exact noRoot A B hDisc hPrimitive (fun r hr ↦ hRoot ⟨r, hr⟩)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2
