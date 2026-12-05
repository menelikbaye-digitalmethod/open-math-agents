import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1

/-! Invariance of the 2-torsion of the Tate-Shafarevich group under admissible
changes of variables of an elliptic curve over `ℚ`. -/

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H2.R1
-- Credit: @ANaka

namespace OMA.WeakBSDR1H3R2H2R1H1

open CategoryTheory WeierstrassCurve WeierstrassCurve.Affine ContinuousCohomology
open scoped Classical

lemma nonsingular_of_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (C : VariableChange F) (x y : F)
    (h : (C • W).Nonsingular x y) :
    W.Nonsingular ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff_variableChange] at h ⊢
  set W0 : WeierstrassCurve F :=
    VariableChange.mk 1 ((C.u : F) ^ 2 * x + C.r) 0
      ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) • W
  set D : VariableChange F := ⟨C.u, 0, C.s, 0⟩
  have hcomp : VariableChange.mk 1 x 0 y * C =
      D * VariableChange.mk 1 ((C.u : F) ^ 2 * x + C.r) 0
        ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) := by
    ext <;> simp [D, VariableChange.mul_def] <;> ring
  have hsmul : VariableChange.mk 1 x 0 y • (C • (W : WeierstrassCurve F)) = D • W0 := by
    rw [← mul_smul, hcomp, mul_smul]
  change (VariableChange.mk 1 x 0 y • (C • (W : WeierstrassCurve F))).toAffine.Nonsingular 0 0 at h
  rw [hsmul] at h
  rw [WeierstrassCurve.Affine.nonsingular_zero] at h ⊢
  simp only [D, WeierstrassCurve.variableChange_a₆,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    zero_mul, mul_zero, add_zero, sub_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)] at h
  have hu0 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := C.u⁻¹.ne_zero
  have ha6 : W0.a₆ = 0 := (mul_eq_zero.mp h.1).resolve_left (pow_ne_zero 6 hu0)
  refine ⟨ha6, ?_⟩
  rcases h.2 with ha3 | ha4
  · left
    intro h0
    exact ha3 (by rw [h0, mul_zero])
  · by_cases h3 : W0.a₃ = 0
    · right
      intro h4
      exact ha4 (by rw [h3, h4]; ring)
    · exact Or.inl h3

lemma negY_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (C : VariableChange F) (x y : F) :
    W.negY ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) =
      (C.u : F) ^ 3 * (C • W).negY x y + C.s * (C.u : F) ^ 2 * x + C.t := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

lemma slope_variableChange {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).Equation x₁ y₁) (h₂ : (C • W).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂)) :
    W.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + C.s * (C.u : F) ^ 2 * x₁ + C.t)
      ((C.u : F) ^ 3 * y₂ + C.s * (C.u : F) ^ 2 * x₂ + C.t) =
      (C.u : F) * (C • W).slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu2 : (C.u : F) ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : (C.u : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
    have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    have hX : (C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r := by rw [hx]
    have hY : (C.u : F) ^ 3 * y₁ + C.s * (C.u : F) ^ 2 * x₁ + C.t ≠
        W.negY ((C.u : F) ^ 2 * x₂ + C.r)
          ((C.u : F) ^ 3 * y₂ + C.s * (C.u : F) ^ 2 * x₂ + C.t) := by
      rw [negY_variableChange, ← hx]
      intro heq
      apply hy
      have h3 : (C.u : F) ^ 3 * y₁ = (C.u : F) ^ 3 * (C • W).negY x₁ y₂ := by
        linear_combination heq
      rw [← hx]
      exact mul_left_cancel₀ hu3 h3
    rw [WeierstrassCurve.Affine.slope_of_Y_ne hX hY,
      WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
    have hden1 : y₁ - (C • W).negY x₁ y₁ ≠ 0 := by
      rw [sub_ne_zero, hx, hy12]
      rwa [hy12] at hy
    have hden2 : ((C.u : F) ^ 3 * y₁ + C.s * (C.u : F) ^ 2 * x₁ + C.t) -
        W.negY ((C.u : F) ^ 2 * x₁ + C.r)
          ((C.u : F) ^ 3 * y₁ + C.s * (C.u : F) ^ 2 * x₁ + C.t) =
        (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₁) := by
      rw [negY_variableChange]
      ring
    rw [hden2, div_eq_iff (mul_ne_zero hu3 hden1)]
    have hmul : ((C.u : F) * ((3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) /
          (y₁ - (C • W).negY x₁ y₁)) + C.s) * ((C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₁)) =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
          C.s * (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₁) := by
      field_simp [hden1]
    rw [hmul]
    simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
    field_simp [hu]
    ring
  · have hX : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      intro heq
      apply hx
      have h2 : (C.u : F) ^ 2 * x₁ = (C.u : F) ^ 2 * x₂ := by linear_combination heq
      exact mul_left_cancel₀ hu2 h2
    rw [WeierstrassCurve.Affine.slope_of_X_ne hX, WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hXsub : ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) ≠ 0 := sub_ne_zero.mpr hX
    field_simp [hu, hxsub, hXsub]
    ring

lemma addX_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (C : VariableChange F) (x₁ x₂ ℓ : F) :
    W.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s) =
      (C.u : F) ^ 2 * (C • W).addX x₁ x₂ ℓ + C.r := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addX, variableChange_def, Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

lemma addY_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (C : VariableChange F) (x₁ x₂ y₁ ℓ : F) :
    W.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + C.s * (C.u : F) ^ 2 * x₁ + C.t) ((C.u : F) * ℓ + C.s) =
      (C.u : F) ^ 3 * (C • W).addY x₁ x₂ y₁ ℓ +
        C.s * (C.u : F) ^ 2 * (C • W).addX x₁ x₂ ℓ + C.t := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, addX_variableChange]
  have hlin : ((C.u : F) * ℓ + C.s) *
        (((C.u : F) ^ 2 * (C • W).addX x₁ x₂ ℓ + C.r) - ((C.u : F) ^ 2 * x₁ + C.r)) +
        ((C.u : F) ^ 3 * y₁ + C.s * (C.u : F) ^ 2 * x₁ + C.t) =
      (C.u : F) ^ 3 * (ℓ * ((C • W).addX x₁ x₂ ℓ - x₁) + y₁) +
        C.s * (C.u : F) ^ 2 * (C • W).addX x₁ x₂ ℓ + C.t := by ring
  rw [hlin, negY_variableChange]

noncomputable def pointHom {F : Type*} [Field F]
    (W₁ W₂ : WeierstrassCurve.Affine F) (C : VariableChange F) (hW : W₁ = C • W₂) :
    W₁.Point →+ W₂.Point where
  toFun P := match P with
    | .zero => .zero
    | .some x y h =>
        .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t)
          (nonsingular_of_variableChange W₂ C x y (hW ▸ h))
  map_zero' := rfl
  map_add' := by
    subst hW
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    have hu2 : (C.u : F) ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hu3 : (C.u : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W₂).negY x₂ y₂
    · have hX : (C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r := by rw [hxy.1]
      have hY : (C.u : F) ^ 3 * y₁ + C.s * (C.u : F) ^ 2 * x₁ + C.t =
          W₂.negY ((C.u : F) ^ 2 * x₂ + C.r)
            ((C.u : F) ^ 3 * y₂ + C.s * (C.u : F) ^ 2 * x₂ + C.t) := by
        rw [negY_variableChange, hxy.1, hxy.2]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
        WeierstrassCurve.Affine.Point.add_of_Y_eq hX hY]
      rfl
    · have hXY : ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
          (C.u : F) ^ 3 * y₁ + C.s * (C.u : F) ^ 2 * x₁ + C.t =
            W₂.negY ((C.u : F) ^ 2 * x₂ + C.r)
              ((C.u : F) ^ 3 * y₂ + C.s * (C.u : F) ^ 2 * x₂ + C.t)) := by
        rintro ⟨hX, hY⟩
        apply hxy
        have hx : x₁ = x₂ := mul_left_cancel₀ hu2 (by linear_combination hX)
        rw [negY_variableChange, hx] at hY
        have hy : y₁ = (C • W₂).negY x₂ y₂ := mul_left_cancel₀ hu3 (by linear_combination hY)
        exact ⟨hx, hy⟩
      rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hXY]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      rw [slope_variableChange W₂ C h₁.1 h₂.1 hxy]
      exact ⟨(addX_variableChange W₂ C x₁ x₂ _).symm, (addY_variableChange W₂ C x₁ x₂ y₁ _).symm⟩

lemma pointHom_comp_inv {F : Type*} [Field F]
    (W₁ W₂ : WeierstrassCurve.Affine F) (C C' : VariableChange F)
    (hC : C' = C⁻¹) (h1 : W₁ = C • W₂) (h2 : W₂ = C' • W₁) (P : W₁.Point) :
    pointHom W₂ W₁ C' h2 (pointHom W₁ W₂ C h1 P) = P := by
  subst hC
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [pointHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WeierstrassCurve.Affine.Point.some.injEq, VariableChange.inv_def, Units.val_inv_eq_inv_val]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    constructor <;> field_simp [hu] <;> ring

lemma baseChange_variableChange_eq (E₁ E₂ : WeierstrassCurve.Affine ℚ) (C : VariableChange ℚ)
    (hE : E₁ = C • E₂) :
    E₁⁄(AlgebraicClosure ℚ) = (C.baseChange (AlgebraicClosure ℚ)) • (E₂⁄(AlgebraicClosure ℚ)) := by
  subst hE
  exact (WeierstrassCurve.map_variableChange (E₂ : WeierstrassCurve ℚ) C
    (algebraMap ℚ (AlgebraicClosure ℚ))).symm

lemma pointHom_galois_comm (E₁ E₂ : WeierstrassCurve.Affine ℚ) (C : VariableChange ℚ)
    (hE : E₁ = C • E₂) (σ : Field.absoluteGaloisGroup ℚ)
    (P : (E₁⁄(AlgebraicClosure ℚ)).Point) :
    pointHom (E₁⁄(AlgebraicClosure ℚ)) (E₂⁄(AlgebraicClosure ℚ))
      (C.baseChange (AlgebraicClosure ℚ)) (baseChange_variableChange_eq E₁ E₂ C hE)
      (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) =
    WeierstrassCurve.Affine.Point.map σ.toAlgHom
      (pointHom (E₁⁄(AlgebraicClosure ℚ)) (E₂⁄(AlgebraicClosure ℚ))
        (C.baseChange (AlgebraicClosure ℚ)) (baseChange_variableChange_eq E₁ E₂ C hE) P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [pointHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq]
    have hu : σ.toAlgHom ((C.baseChange (AlgebraicClosure ℚ)).u : AlgebraicClosure ℚ) =
        ((C.baseChange (AlgebraicClosure ℚ)).u : AlgebraicClosure ℚ) := by
      change σ.toAlgHom (algebraMap ℚ (AlgebraicClosure ℚ) (C.u : ℚ)) =
        algebraMap ℚ (AlgebraicClosure ℚ) (C.u : ℚ)
      exact σ.toAlgHom.commutes (C.u : ℚ)
    have hr : σ.toAlgHom (C.baseChange (AlgebraicClosure ℚ)).r =
        (C.baseChange (AlgebraicClosure ℚ)).r := σ.toAlgHom.commutes C.r
    have hs : σ.toAlgHom (C.baseChange (AlgebraicClosure ℚ)).s =
        (C.baseChange (AlgebraicClosure ℚ)).s := σ.toAlgHom.commutes C.s
    have ht : σ.toAlgHom (C.baseChange (AlgebraicClosure ℚ)).t =
        (C.baseChange (AlgebraicClosure ℚ)).t := σ.toAlgHom.commutes C.t
    simp only [map_add, map_mul, map_pow, hu, hr, hs, ht, and_self]

noncomputable def galoisRepHom (E₁ E₂ : WeierstrassCurve.Affine ℚ) (C : VariableChange ℚ)
    (hE : E₁ = C • E₂) :
    E₁.galoisRepresentation ⟶ E₂.galoisRepresentation := by
  letI : TopologicalSpace (E₁⁄(AlgebraicClosure ℚ)).Point := ⊥
  letI : TopologicalSpace (E₂⁄(AlgebraicClosure ℚ)).Point := ⊥
  haveI : DiscreteTopology (E₁⁄(AlgebraicClosure ℚ)).Point := ⟨rfl⟩
  let f : (E₁⁄(AlgebraicClosure ℚ)).Point →+ (E₂⁄(AlgebraicClosure ℚ)).Point :=
    pointHom (E₁⁄(AlgebraicClosure ℚ)) (E₂⁄(AlgebraicClosure ℚ))
      (C.baseChange (AlgebraicClosure ℚ)) (baseChange_variableChange_eq E₁ E₂ C hE)
  let clm : (E₁⁄(AlgebraicClosure ℚ)).Point →L[ℤ] (E₂⁄(AlgebraicClosure ℚ)).Point :=
    { toLinearMap := f.toIntLinearMap
      cont := continuous_of_discreteTopology }
  exact ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ))
    { toContinuousLinearMap := clm
      isIntertwining' := fun σ => by
        ext P
        exact pointHom_galois_comm E₁ E₂ C hE σ P }

lemma galoisRepHom_comp_inv (E₁ E₂ : WeierstrassCurve.Affine ℚ) (C C' : VariableChange ℚ)
    (hC : C' = C⁻¹) (h1 : E₁ = C • E₂) (h2 : E₂ = C' • E₁) :
    CategoryStruct.comp (galoisRepHom E₁ E₂ C h1) (galoisRepHom E₂ E₁ C' h2) =
      𝟙 E₁.galoisRepresentation := by
  subst hC
  ext P
  change pointHom (E₂⁄(AlgebraicClosure ℚ)) (E₁⁄(AlgebraicClosure ℚ))
      (C⁻¹.baseChange (AlgebraicClosure ℚ)) (baseChange_variableChange_eq E₂ E₁ C⁻¹ h2)
      (pointHom (E₁⁄(AlgebraicClosure ℚ)) (E₂⁄(AlgebraicClosure ℚ))
        (C.baseChange (AlgebraicClosure ℚ)) (baseChange_variableChange_eq E₁ E₂ C h1) P) = P
  have hinv : C⁻¹.baseChange (AlgebraicClosure ℚ) = (C.baseChange (AlgebraicClosure ℚ))⁻¹ :=
    map_inv (VariableChange.mapHom (algebraMap ℚ (AlgebraicClosure ℚ))) C
  exact pointHom_comp_inv (E₁⁄(AlgebraicClosure ℚ)) (E₂⁄(AlgebraicClosure ℚ))
    (C.baseChange (AlgebraicClosure ℚ)) (C⁻¹.baseChange (AlgebraicClosure ℚ)) hinv
    (baseChange_variableChange_eq E₁ E₂ C h1) (baseChange_variableChange_eq E₂ E₁ C⁻¹ h2) P

lemma cohMap_comp_id_eq_id {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B : TopRep.{0} ℤ G} (f : A ⟶ B) (g : B ⟶ A) (hfg : CategoryStruct.comp f g = 𝟙 A) (n : ℕ) :
    CategoryStruct.comp
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) (X := A) (Y := B) f n)
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) (X := B) (Y := A) g n) =
    𝟙 (continuousCohomology n A) := by
  rw [← ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g n]
  have h : CategoryStruct.comp ((TopRep.resFunctor (ContinuousMonoidHom.id G : G →* G)).map f) g =
      (𝟙 A : TopRep.res (ContinuousMonoidHom.id G : G →* G) A ⟶ A) := hfg
  exact (congrArg (fun m => ContinuousCohomology.map (ContinuousMonoidHom.id G) m n) h).trans
    (ContinuousCohomology.map_id A n)

lemma cohMap_res_comm {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : H →ₜ* G) {A B : TopRep.{0} ℤ G} (f : A ⟶ B) (n : ℕ) :
    let f' : TopRep.res (φ : H →* G) A ⟶ TopRep.res (φ : H →* G) B :=
      (TopRep.resFunctor (φ : H →* G)).map f
    CategoryStruct.comp
      (ContinuousCohomology.map (ContinuousMonoidHom.id G) (X := A) (Y := B) f n)
      (ContinuousCohomology.map φ (X := B) (Y := TopRep.res (φ : H →* G) B)
        (𝟙 (TopRep.res (φ : H →* G) B)) n) =
    CategoryStruct.comp
      (ContinuousCohomology.map φ (X := A) (Y := TopRep.res (φ : H →* G) A)
        (𝟙 (TopRep.res (φ : H →* G) A)) n)
      (ContinuousCohomology.map (ContinuousMonoidHom.id H)
        (X := TopRep.res (φ : H →* G) A) (Y := TopRep.res (φ : H →* G) B) f' n) := by
  intro f'
  have h1 := ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) φ
    (X := A) (Y := B) (Z := TopRep.res (φ : H →* G) B) f (𝟙 (TopRep.res (φ : H →* G) B)) n
  have h2 := ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id H)
    (X := A) (Y := TopRep.res (φ : H →* G) A) (Z := TopRep.res (φ : H →* G) B)
    (𝟙 (TopRep.res (φ : H →* G) A)) f' n
  rw [← h1, ← h2]
  have hm : CategoryStruct.comp
      ((TopRep.resFunctor (φ : H →* G)).map (X := TopRep.res (ContinuousMonoidHom.id G : G →* G) A)
        (Y := B) f)
      (𝟙 (TopRep.res (φ : H →* G) B)) =
    CategoryStruct.comp
      ((TopRep.resFunctor (ContinuousMonoidHom.id H : H →* H)).map
        (X := TopRep.res (φ : H →* G) A) (Y := TopRep.res (φ : H →* G) A)
        (𝟙 (TopRep.res (φ : H →* G) A)))
      f' := by
    ext
    rfl
  exact congrArg (fun m => ContinuousCohomology.map φ (X := A) (Y := TopRep.res (φ : H →* G) B) m n) hm

lemma cohMap_mem_tateShafarevich {K : Type} [Field K] {V : Type}
    (fV : V → Type) [∀ v, Field (fV v)] [∀ v, Algebra K (fV v)]
    {A B : TopRep.{0} ℤ (Field.absoluteGaloisGroup K)} (f : A ⟶ B) (n : ℕ)
    (x : continuousCohomology n A) (hx : x ∈ ContinuousCohomology.tateShafarevich fV A n) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
      (X := A) (Y := B) f n).hom x ∈
      ContinuousCohomology.tateShafarevich fV B n := by
  rw [ContinuousCohomology.mem_tateShafarevich] at hx ⊢
  intro v
  let φ := Field.absoluteGaloisGroup.map (algebraMap K (fV v))
  have hcomm := congrArg (fun m => m.hom x) (cohMap_res_comm φ f n)
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at hcomm
  rw [hcomm, hx v, map_zero]

noncomputable def tateShafarevichEquiv (E : WeierstrassCurve.Affine ℚ) (C : VariableChange ℚ) :
    E.tateShafarevich ≃+ (C • E).tateShafarevich := by
  have h1 : E = C⁻¹ • (C • E) := (inv_smul_smul C E).symm
  let f : E.galoisRepresentation ⟶ (C • E).galoisRepresentation :=
    galoisRepHom E (C • E) C⁻¹ h1
  let g : (C • E).galoisRepresentation ⟶ E.galoisRepresentation :=
    galoisRepHom (C • E) E C rfl
  have hfg : CategoryStruct.comp f g = 𝟙 E.galoisRepresentation :=
    galoisRepHom_comp_inv E (C • E) C⁻¹ C (inv_inv C).symm h1 rfl
  have hgf : CategoryStruct.comp g f = 𝟙 (C • E).galoisRepresentation :=
    galoisRepHom_comp_inv (C • E) E C C⁻¹ rfl rfl h1
  let F := ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ))
    (X := E.galoisRepresentation) (Y := (C • E).galoisRepresentation) f 1
  let G := ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ))
    (X := (C • E).galoisRepresentation) (Y := E.galoisRepresentation) g 1
  have hFG : ∀ x, G.hom (F.hom x) = x := by
    intro x
    have hcomp := congrArg (fun m => m.hom x) (cohMap_comp_id_eq_id f g hfg 1)
    simpa only [TopModuleCat.hom_comp, TopModuleCat.hom_id, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using hcomp
  have hGF : ∀ x, F.hom (G.hom x) = x := by
    intro x
    have hcomp := congrArg (fun m => m.hom x) (cohMap_comp_id_eq_id g f hgf 1)
    simpa only [TopModuleCat.hom_comp, TopModuleCat.hom_id, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using hcomp
  have hFmem : ∀ x ∈ E.tateShafarevich, F.hom x ∈ (C • E).tateShafarevich := by
    intro x hx
    exact ⟨cohMap_mem_tateShafarevich _ f 1 x hx.1, cohMap_mem_tateShafarevich _ f 1 x hx.2⟩
  have hGmem : ∀ x ∈ (C • E).tateShafarevich, G.hom x ∈ E.tateShafarevich := by
    intro x hx
    exact ⟨cohMap_mem_tateShafarevich _ g 1 x hx.1, cohMap_mem_tateShafarevich _ g 1 x hx.2⟩
  refine
    { toFun := fun x => ⟨F.hom x.1, hFmem x.1 x.2⟩
      invFun := fun y => ⟨G.hom y.1, hGmem y.1 y.2⟩
      left_inv := fun x => Subtype.ext (hFG x.1)
      right_inv := fun y => Subtype.ext (hGF y.1)
      map_add' := fun x y => Subtype.ext (map_add F.hom x.1 y.1) }

end OMA.WeakBSDR1H3R2H2R1H1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1.H1 := by
  intro E _ C hfin
  let e := OMA.WeakBSDR1H3R2H2R1H1.tateShafarevichEquiv E C
  refine Finite.of_equiv {x : (C • E).tateShafarevich // (2 : ℕ) • x = 0}
    { toFun := fun y => ⟨e.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩
      invFun := fun x => ⟨e x.1, by rw [← map_nsmul, x.2, map_zero]⟩
      left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1) }
