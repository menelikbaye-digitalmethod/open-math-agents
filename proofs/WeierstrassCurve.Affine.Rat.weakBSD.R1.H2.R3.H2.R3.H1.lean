import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3
-- Credit: @ANaka

namespace OMA.H1Proof

open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve

section CohomologyTransfer

open scoped Classical

universe u v

lemma resolutionMap_add {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f g : res φ X ⟶ Y) (i : ℕ) :
    resolutionMap φ (f + g) i = resolutionMap φ f i + resolutionMap φ g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionMap_succ, resolutionMap_succ, resolutionMap_succ, ih]
    ext F x
    rfl

lemma cochainsMap_add {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f g : res φ X ⟶ Y) :
    cochainsMap φ (f + g) = cochainsMap φ f + cochainsMap φ g := by
  ext i v
  exact Subtype.ext (congr($(resolutionMap_add φ f g (i + 1)).hom v.1))

lemma continuousCohomology_map_add {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f g : res φ X ⟶ Y) (n : ℕ) :
    ContinuousCohomology.map φ (f + g) n =
      ContinuousCohomology.map φ f n + ContinuousCohomology.map φ g n := by
  simp only [ContinuousCohomology.map, cochainsMap_add, HomologicalComplex.homologyMap_add]

lemma continuousCohomology_map_comm_res {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y : TopRep k G} (Φ : X ⟶ Y) (ψ : H →ₜ* G) (n : ℕ) :
    CategoryStruct.comp
        (ContinuousCohomology.map (ContinuousMonoidHom.id G) Φ n)
        (ContinuousCohomology.map ψ (𝟙 _) n) =
      CategoryStruct.comp
        (ContinuousCohomology.map ψ (𝟙 _) n)
        (ContinuousCohomology.map (ContinuousMonoidHom.id H) ((resFunctor (ψ : H →* G)).map Φ) n) := by
  have h1 := ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) ψ Φ (𝟙 _) n
  have h2 := ContinuousCohomology.map_comp ψ (ContinuousMonoidHom.id H) (𝟙 _)
    ((resFunctor (ψ : H →* G)).map Φ) n
  rw [← h1, ← h2]
  rfl

noncomputable def galoisHom {E V : WeierstrassCurve.Affine ℚ}
    (φ : (E.baseChange (AlgebraicClosure ℚ)).Point →+ (V.baseChange (AlgebraicClosure ℚ)).Point)
    (hφ : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : (E.baseChange (AlgebraicClosure ℚ)).Point),
      φ (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom (φ P)) :
    E.galoisRepresentation ⟶ V.galoisRepresentation :=
  ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ))
    (X := E.galoisRepresentation) (Y := V.galoisRepresentation)
    { toLinearMap := φ.toIntLinearMap
      cont := by
        let : DiscreteTopology E.galoisRepresentation.V :=
          ⟨E.galoisRepresentation.hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
        exact continuous_of_discreteTopology
      isIntertwining' := fun σ ↦ by
        ext P
        exact hφ σ P }

noncomputable def shaMap {E V : WeierstrassCurve.Affine ℚ}
    (Φ : E.galoisRepresentation ⟶ V.galoisRepresentation) :
    E.tateShafarevich →+ V.tateShafarevich :=
  ((ContinuousCohomology.map (ContinuousMonoidHom.id _) Φ 1).hom.toAddMonoidHom.comp
    E.tateShafarevich.subtype).codRestrict V.tateShafarevich fun ⟨x, hx⟩ ↦ by
      have hx' : (∀ v : NumberField.InfinitePlace ℚ,
          (ContinuousCohomology.map
            (Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion)) (𝟙 _) 1).hom x = 0) ∧
          (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
          (ContinuousCohomology.map
            (Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ))) (𝟙 _) 1).hom x = 0) := by
        simpa only [WeierstrassCurve.Affine.tateShafarevich, AddSubgroup.mem_inf,
          ContinuousCohomology.mem_tateShafarevich] using hx
      rw [WeierstrassCurve.Affine.tateShafarevich, AddSubgroup.mem_inf,
        ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich]
      constructor
      · intro v
        have hcomm := continuousCohomology_map_comm_res Φ
          (Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion)) 1
        have h := congr($(hcomm).hom x)
        exact h.trans (by
          change (ContinuousCohomology.map (ContinuousMonoidHom.id _) _ 1).hom
            ((ContinuousCohomology.map
              (Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion)) (𝟙 _) 1).hom x) = 0
          rw [hx'.1 v, map_zero])
      · intro v
        have hcomm := continuousCohomology_map_comm_res Φ
          (Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ))) 1
        have h := congr($(hcomm).hom x)
        exact h.trans (by
          change (ContinuousCohomology.map (ContinuousMonoidHom.id _) _ 1).hom
            ((ContinuousCohomology.map
              (Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ))) (𝟙 _) 1).hom x) = 0
          rw [hx'.2 v, map_zero])

lemma sha_maps_of_isogeny {E V : WeierstrassCurve.Affine ℚ}
    (φ : (E.baseChange (AlgebraicClosure ℚ)).Point →+ (V.baseChange (AlgebraicClosure ℚ)).Point)
    (ψ : (V.baseChange (AlgebraicClosure ℚ)).Point →+ (E.baseChange (AlgebraicClosure ℚ)).Point)
    (hφ : ∀ (σ : Field.absoluteGaloisGroup ℚ) (P : (E.baseChange (AlgebraicClosure ℚ)).Point),
      φ (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom (φ P))
    (hψ : ∀ (σ : Field.absoluteGaloisGroup ℚ) (Q : (V.baseChange (AlgebraicClosure ℚ)).Point),
      ψ (WeierstrassCurve.Affine.Point.map σ.toAlgHom Q) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom (ψ Q))
    (hψφ : ∀ P, ψ (φ P) = P + P) :
    ∃ (f : E.tateShafarevich →+ V.tateShafarevich)
      (g : V.tateShafarevich →+ E.tateShafarevich),
      ∀ x : E.tateShafarevich, g (f x) = (2 : ℕ) • x := by
  let Φ := galoisHom φ hφ
  let Ψ := galoisHom ψ hψ
  have hcomp : CategoryStruct.comp Φ Ψ =
      𝟙 E.galoisRepresentation + 𝟙 E.galoisRepresentation := by
    ext P
    exact hψφ P
  refine ⟨shaMap Φ, shaMap Ψ, fun x ↦ ?_⟩
  apply Subtype.ext
  have h1 := ContinuousCohomology.map_comp
    (X := E.galoisRepresentation) (Y := V.galoisRepresentation) (Z := E.galoisRepresentation)
    (ContinuousMonoidHom.id _) (ContinuousMonoidHom.id _) Φ Ψ 1
  have h2 : CategoryStruct.comp
      (ContinuousCohomology.map (X := E.galoisRepresentation)
        (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) Φ 1)
      (ContinuousCohomology.map (X := V.galoisRepresentation)
        (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) Ψ 1) =
      𝟙 _ + 𝟙 _ := by
    calc CategoryStruct.comp
          (ContinuousCohomology.map (X := E.galoisRepresentation)
            (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) Φ 1)
          (ContinuousCohomology.map (X := V.galoisRepresentation)
            (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) Ψ 1)
        = ContinuousCohomology.map
            ((ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)).comp (ContinuousMonoidHom.id _))
            (CategoryStruct.comp
              ((resFunctor ((ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) :
                Field.absoluteGaloisGroup ℚ →* Field.absoluteGaloisGroup ℚ)).map Φ) Ψ) 1 := h1.symm
      _ = ContinuousCohomology.map (X := E.galoisRepresentation)
            (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ))
            (CategoryStruct.comp Φ Ψ) 1 := rfl
      _ = ContinuousCohomology.map (X := E.galoisRepresentation)
            (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ))
            (𝟙 E.galoisRepresentation + 𝟙 E.galoisRepresentation) 1 := by
          exact congrArg (fun f : res ((ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) :
              Field.absoluteGaloisGroup ℚ →* Field.absoluteGaloisGroup ℚ) E.galoisRepresentation ⟶
              E.galoisRepresentation ↦
            ContinuousCohomology.map (X := E.galoisRepresentation)
              (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)) f 1) hcomp
      _ = 𝟙 _ + 𝟙 _ :=
          (continuousCohomology_map_add (X := E.galoisRepresentation)
            (Y := E.galoisRepresentation) (ContinuousMonoidHom.id _)
            (𝟙 E.galoisRepresentation) (𝟙 E.galoisRepresentation) 1).trans
            (by rw [ContinuousCohomology.map_id])
  change (CategoryStruct.comp
    (ContinuousCohomology.map (X := E.galoisRepresentation) (ContinuousMonoidHom.id _) Φ 1)
    (ContinuousCohomology.map (X := V.galoisRepresentation) (ContinuousMonoidHom.id _) Ψ 1)).hom
      x.val = ((2 : ℕ) • x).val
  rw [h2]
  change x.val + x.val = (2 : ℕ) • x.val
  rw [two_nsmul]

end CohomologyTransfer

section VariableChangeHom

variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def pointCast {W₁ W₂ : Affine F} (h : W₁ = W₂) : W₁.Point →+ W₂.Point := by
  subst h
  exact AddMonoidHom.id _

lemma pointCast_zero {W₁ W₂ : Affine F} (h : W₁ = W₂) : pointCast h 0 = 0 := by
  subst h; rfl

lemma pointCast_some {W₁ W₂ : Affine F} (h : W₁ = W₂) {x y : F} (hn : W₁.Nonsingular x y) :
    pointCast h (.some x y hn) = .some x y (h ▸ hn) := by
  subst h; rfl

lemma pointCast_symm_apply {W₁ W₂ : Affine F} (h : W₁ = W₂) (P : W₁.Point) :
    pointCast h.symm (pointCast h P) = P := by
  subst h; rfl

lemma isElliptic_baseChange (W : Affine ℚ) [W.IsElliptic] :
    (W.baseChange (AlgebraicClosure ℚ)).IsElliptic := by
  rw [isElliptic_iff]
  change IsUnit ((W : WeierstrassCurve ℚ).map (algebraMap ℚ (AlgebraicClosure ℚ))).Δ
  rw [WeierstrassCurve.map_Δ]
  exact W.isUnit_Δ.map _

omit [DecidableEq F] in
lemma vc_equation_iff (C : VariableChange F) (W : Affine F) (x y : F) :
    (C • (W : WeierstrassCurve F)).toAffine.Equation x y ↔
      W.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  rw [Affine.equation_iff, Affine.equation_iff]
  change y ^ 2 + (C • (W : WeierstrassCurve F)).a₁ * x * y + (C • (W : WeierstrassCurve F)).a₃ * y =
      x ^ 3 + (C • (W : WeierstrassCurve F)).a₂ * x ^ 2 + (C • (W : WeierstrassCurve F)).a₄ * x +
      (C • (W : WeierstrassCurve F)).a₆ ↔ _
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination h

omit [DecidableEq F] in
lemma vc_negY (C : VariableChange F) (W : Affine F) (x y : F) :
    W.negY (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) =
      C.u ^ 3 * (C • (W : WeierstrassCurve F)).toAffine.negY x y + C.u ^ 2 * C.s * x + C.t := by
  simp only [Affine.negY]
  change _ = (C.u : F) ^ 3 * (-y - (C • (W : WeierstrassCurve F)).a₁ * x -
    (C • (W : WeierstrassCurve F)).a₃) + (C.u : F) ^ 2 * C.s * x + C.t
  simp only [variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp
  ring

lemma vc_slope (C : VariableChange F) (W : Affine F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • (W : WeierstrassCurve F)).toAffine.Equation x₁ y₁)
    (h₂ : (C • (W : WeierstrassCurve F)).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • (W : WeierstrassCurve F)).toAffine.negY x₂ y₂)) :
    W.slope (C.u ^ 2 * x₁ + C.r) (C.u ^ 2 * x₂ + C.r)
        (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₂ + C.t) =
      C.u * (C • (W : WeierstrassCurve F)).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • (W : WeierstrassCurve F)).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t ≠
        W.negY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [vc_negY]
      intro heq
      apply hy
      have : (C.u : F) ^ 3 * y₁ = (C.u : F) ^ 3 * (C • (W : WeierstrassCurve F)).toAffine.negY x₁ y₁ := by
        linear_combination heq
      exact mul_left_cancel₀ (pow_ne_zero 3 hu) this
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy]
    have hden' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t -
        W.negY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ≠ 0 :=
      sub_ne_zero.mpr hy'
    simp only [Affine.negY] at hden' ⊢
    change _ = (C.u : F) * ((3 * x₁ ^ 2 + 2 * (C • (W : WeierstrassCurve F)).a₂ * x₁ +
      (C • (W : WeierstrassCurve F)).a₄ - (C • (W : WeierstrassCurve F)).a₁ * y₁) /
      (y₁ - (-y₁ - (C • (W : WeierstrassCurve F)).a₁ * x₁ - (C • (W : WeierstrassCurve F)).a₃))) + C.s
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      Units.val_inv_eq_inv_val]
    set D : F := 2 * (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * x₁ * W.a₁ +
      2 * (C.u : F) ^ 2 * C.s * x₁ + C.r * W.a₁ + 2 * C.t + W.a₃ with hD_def
    have hD_ne : D ≠ 0 := by
      intro h0
      apply hden'
      linear_combination h0
    have hden_eq : y₁ - (-y₁ - (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x₁ -
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) = D / (C.u : F) ^ 3 := by
      rw [hD_def]; field_simp; ring
    have hden'_eq : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t -
        (-((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) -
          W.a₁ * ((C.u : F) ^ 2 * x₁ + C.r) - W.a₃) = D := by
      rw [hD_def]; ring
    rw [hden_eq, hden'_eq]
    field_simp
    rw [hD_def]
    ring
  · have hx' : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      intro heq
      apply hx
      exact mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel heq)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) ≠ 0 :=
      sub_ne_zero.mpr hx'
    field_simp
    ring

omit [DecidableEq F] in
lemma vc_addX (C : VariableChange F) (W : Affine F) (x₁ x₂ ℓ : F) :
    W.addX (C.u ^ 2 * x₁ + C.r) (C.u ^ 2 * x₂ + C.r) (C.u * ℓ + C.s) =
      C.u ^ 2 * (C • (W : WeierstrassCurve F)).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp only [Affine.addX]
  change _ = (C.u : F) ^ 2 * (ℓ ^ 2 + (C • (W : WeierstrassCurve F)).a₁ * ℓ -
    (C • (W : WeierstrassCurve F)).a₂ - x₁ - x₂) + C.r
  simp only [variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp
  ring

omit [DecidableEq F] in
lemma vc_addY (C : VariableChange F) (W : Affine F) (x₁ x₂ y₁ ℓ : F) :
    W.addY (C.u ^ 2 * x₁ + C.r) (C.u ^ 2 * x₂ + C.r)
        (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) (C.u * ℓ + C.s) =
      C.u ^ 3 * (C • (W : WeierstrassCurve F)).toAffine.addY x₁ x₂ y₁ ℓ +
        C.u ^ 2 * C.s * (C • (W : WeierstrassCurve F)).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, vc_addX]
  change _ = (C.u : F) ^ 3 * (-(ℓ * ((C • (W : WeierstrassCurve F)).toAffine.addX x₁ x₂ ℓ - x₁) + y₁) -
    (C • (W : WeierstrassCurve F)).a₁ * (C • (W : WeierstrassCurve F)).toAffine.addX x₁ x₂ ℓ -
    (C • (W : WeierstrassCurve F)).a₃) +
    (C.u : F) ^ 2 * C.s * (C • (W : WeierstrassCurve F)).toAffine.addX x₁ x₂ ℓ + C.t
  simp only [variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp
  ring

noncomputable def vcHom (C : VariableChange F) (W : Affine F) [W.IsElliptic] :
    (C • (W : WeierstrassCurve F)).toAffine.Point →+ W.Point where
  toFun
    | .zero => 0
    | .some x y h =>
      .some (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
        (W.equation_iff_nonsingular.mp ((vc_equation_iff C W x y).mp h.1))
  map_zero' := rfl
  map_add' P Q := by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rfl
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • (W : WeierstrassCurve F)).toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      refine (Affine.Point.add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [hxy.1, hxy.2, vc_negY]
    · have hxy' : ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
          (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
            W.negY ((C.u : F) ^ 2 * x₂ + C.r)
              ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
        rintro ⟨hx', hy'⟩
        apply hxy
        have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel hx')
        refine ⟨hx, ?_⟩
        subst hx
        rw [vc_negY] at hy'
        have : (C.u : F) ^ 3 * y₁ =
            (C.u : F) ^ 3 * (C • (W : WeierstrassCurve F)).toAffine.negY x₁ y₂ := by
          linear_combination hy'
        exact mul_left_cancel₀ (pow_ne_zero 3 hu) this
      rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
      simp only [Affine.Point.some.injEq]
      rw [vc_slope C W h₁.1 h₂.1 hxy, vc_addX, vc_addY]
      exact ⟨rfl, rfl⟩

noncomputable def vcHomOfEq {W W' : Affine F} [W.IsElliptic] (C : VariableChange F)
    (hW : (C • (W : WeierstrassCurve F)).toAffine = W') : W'.Point →+ W.Point :=
  (vcHom C W).comp (pointCast hW.symm)

noncomputable def vcHomOfEqSymm {W W' : Affine F} [W.IsElliptic] (C : VariableChange F)
    (hW : (C • (W : WeierstrassCurve F)).toAffine = W') : W.Point →+ W'.Point :=
  haveI : W'.IsElliptic := by
    rw [← hW]
    infer_instance
  vcHomOfEq C⁻¹ (by
    have hW' : (W' : WeierstrassCurve F) = C • (W : WeierstrassCurve F) := hW.symm
    rw [hW', inv_smul_smul])

lemma vcHomOfEq_some {W W' : Affine F} [W.IsElliptic] (C : VariableChange F)
    (hW : (C • (W : WeierstrassCurve F)).toAffine = W') {x y : F} (h : W'.Nonsingular x y) :
    vcHomOfEq C hW (.some x y h) =
      .some (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
        (W.equation_iff_nonsingular.mp ((vc_equation_iff C W x y).mp (hW ▸ h).1)) := by
  subst hW
  rfl

lemma vcHomOfEq_symm_apply {W W' : Affine F} [W.IsElliptic] (C : VariableChange F)
    (hW : (C • (W : WeierstrassCurve F)).toAffine = W') (P : W'.Point) :
    vcHomOfEqSymm C hW (vcHomOfEq C hW P) = P := by
  subst hW
  rcases P with _ | ⟨x, y, h⟩
  · change vcHomOfEqSymm C rfl (vcHomOfEq C rfl 0) = 0
    simp only [map_zero]
  · simp only [vcHomOfEqSymm, vcHomOfEq_some, Affine.Point.some.injEq]
    simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    constructor <;> field_simp <;> ring

lemma vcHomOfEq_apply_symm {W W' : Affine F} [W.IsElliptic] (C : VariableChange F)
    (hW : (C • (W : WeierstrassCurve F)).toAffine = W') (P : W.Point) :
    vcHomOfEq C hW (vcHomOfEqSymm C hW P) = P := by
  subst hW
  rcases P with _ | ⟨x, y, h⟩
  · change vcHomOfEq C rfl (vcHomOfEqSymm C rfl 0) = 0
    simp only [map_zero]
  · simp only [vcHomOfEqSymm, vcHomOfEq_some, Affine.Point.some.injEq]
    simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    constructor <;> field_simp <;> ring

lemma vcHomOfEq_galois [DecidableEq (AlgebraicClosure ℚ)] {W W' : Affine ℚ} [W.IsElliptic]
    (C : VariableChange ℚ)
    (hW_bc : ((C.baseChange (AlgebraicClosure ℚ)) •
      ((W.baseChange (AlgebraicClosure ℚ)) : WeierstrassCurve (AlgebraicClosure ℚ))).toAffine =
      W'.baseChange (AlgebraicClosure ℚ))
    (σ : Field.absoluteGaloisGroup ℚ) (P : (W'.baseChange (AlgebraicClosure ℚ)).Point) :
    haveI : (W.baseChange (AlgebraicClosure ℚ)).IsElliptic := isElliptic_baseChange W
    vcHomOfEq (C.baseChange (AlgebraicClosure ℚ)) hW_bc (Affine.Point.map σ.toAlgHom P) =
      Affine.Point.map σ.toAlgHom (vcHomOfEq (C.baseChange (AlgebraicClosure ℚ)) hW_bc P) := by
  let : (W.baseChange (AlgebraicClosure ℚ)).IsElliptic := isElliptic_baseChange W
  rcases P with _ | ⟨x, y, h⟩
  · change vcHomOfEq (C.baseChange (AlgebraicClosure ℚ)) hW_bc (Affine.Point.map σ.toAlgHom 0) =
      Affine.Point.map σ.toAlgHom (vcHomOfEq (C.baseChange (AlgebraicClosure ℚ)) hW_bc 0)
    simp only [map_zero]
  · simp only [Affine.Point.map_some, vcHomOfEq_some, Affine.Point.some.injEq]
    simp only [VariableChange.baseChange, VariableChange.map, Units.coe_map, MonoidHom.coe_coe]
    simp [map_add, map_mul, map_pow]

end VariableChangeHom

section TwoIsogeny

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

abbrev shortCurve (a b : F) : Affine F := ⟨0, a, 0, b, 0⟩

omit [CharZero F] [DecidableEq F] in
lemma shortCurve_Δ (a b : F) : (shortCurve a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [Δ, b₂, b₄, b₆, b₈]
  ring

omit [DecidableEq F] in
lemma shortCurve_isElliptic {a b : F} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve a b).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, shortCurve_Δ]
  have h16 : (16 : F) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hb)) hd

omit [CharZero F] [DecidableEq F] in
lemma shortCurve_equation_iff (a b x y : F) :
    (shortCurve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [Affine.equation_iff]
  simp

omit [CharZero F] [DecidableEq F] in
lemma shortCurve_negY (a b x y : F) : (shortCurve a b).negY x y = -y := by
  simp [Affine.negY]

omit [CharZero F] [DecidableEq F] in
lemma shortCurve_eq_zero_of_x_eq_zero {a b y : F} (h : (shortCurve a b).Equation 0 y) : y = 0 := by
  rw [shortCurve_equation_iff] at h
  have : y ^ 2 = 0 := by simpa using h
  exact sq_eq_zero_iff.mp this

omit [CharZero F] [DecidableEq F] in
lemma twoIsogeny_equation {a b x y : F} (hx : x ≠ 0)
    (heq : (shortCurve a b).Equation x y) :
    (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Equation (y ^ 2 / x ^ 2) (y * (x ^ 2 - b) / x ^ 2) := by
  rw [shortCurve_equation_iff] at heq ⊢
  have hX : y ^ 2 / x ^ 2 = x + a + b / x := by
    field_simp
    linear_combination heq
  have hfactor : (y ^ 2 / x ^ 2) ^ 3 + -2 * a * (y ^ 2 / x ^ 2) ^ 2 + (a ^ 2 - 4 * b) * (y ^ 2 / x ^ 2) =
      (y ^ 2 / x ^ 2) * ((y ^ 2 / x ^ 2 - a) ^ 2 - 4 * b) := by ring
  rw [hfactor, hX]
  field_simp
  linear_combination (x ^ 2 - b) ^ 2 * heq

noncomputable def twoIsogenyFun (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve a b).Point → (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Point
  | .zero => 0
  | .some x y h =>
    if hx : x = 0 then 0
    else
      haveI : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).IsElliptic :=
        shortCurve_isElliptic hd (by
          have h16 : (16 : F) ≠ 0 := by norm_num
          convert mul_ne_zero h16 hb using 1; ring)
      .some (y ^ 2 / x ^ 2) (y * (x ^ 2 - b) / x ^ 2)
        ((shortCurve (-2 * a) (a ^ 2 - 4 * b)).equation_iff_nonsingular.mp
          (twoIsogeny_equation hx h.1))

lemma twoIsogenyFun_neg (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    twoIsogenyFun a b hb hd (-P) = -twoIsogenyFun a b hb hd P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [Affine.Point.neg_some, twoIsogenyFun]
    split_ifs with hx
    · rfl
    · simp only [Affine.Point.neg_some, Affine.Point.some.injEq, shortCurve_negY]
      exact ⟨by ring, by ring⟩

noncomputable def originPt (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve a b).Point :=
  haveI : (shortCurve a b).IsElliptic := shortCurve_isElliptic hb hd
  .some 0 0 ((shortCurve a b).equation_iff_nonsingular.mp (by rw [shortCurve_equation_iff]; ring))

omit [DecidableEq F] in
lemma originPt_ne_zero (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    originPt a b hb hd ≠ 0 :=
  Affine.Point.some_ne_zero _

lemma originPt_add_self (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    originPt a b hb hd + originPt a b hb hd = 0 := by
  simp only [originPt]
  exact Affine.Point.add_of_Y_eq rfl (by simp)

omit [DecidableEq F] in
lemma originPt_neg (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    -originPt a b hb hd = originPt a b hb hd := by
  simp only [originPt, Affine.Point.neg_some, shortCurve_negY, neg_zero]

lemma add_originPt_x {a b x y : F} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) (hx : x ≠ 0)
    (h : (shortCurve a b).Nonsingular x y) :
    ∃ h' : (shortCurve a b).Nonsingular (b / x) (-b * y / x ^ 2),
      Affine.Point.some x y h + originPt a b hb hd = .some (b / x) (-b * y / x ^ 2) h' := by
  have : (shortCurve a b).IsElliptic := shortCurve_isElliptic hb hd
  have h0 : (shortCurve a b).Nonsingular 0 0 :=
    (shortCurve a b).equation_iff_nonsingular.mp (by rw [shortCurve_equation_iff]; ring)
  have hx3 : (shortCurve a b).addX x 0 ((shortCurve a b).slope x 0 y 0) = b / x := by
    rw [Affine.slope_of_X_ne hx]
    simp only [Affine.addX, sub_zero]
    have heq := (shortCurve_equation_iff a b x y).mp h.1
    change (y / x) ^ 2 + 0 * (y / x) - a - x = b / x
    field_simp
    linear_combination heq
  have hy3 : (shortCurve a b).addY x 0 y ((shortCurve a b).slope x 0 y 0) = -b * y / x ^ 2 := by
    rw [Affine.addY, Affine.negAddY, shortCurve_negY, hx3, Affine.slope_of_X_ne hx]
    simp only [sub_zero]
    field_simp
    ring
  have hns : (shortCurve a b).Nonsingular (b / x) (-b * y / x ^ 2) := by
    rw [← hx3, ← hy3]
    exact Affine.nonsingular_add h h0 (fun hxy ↦ hx hxy.1)
  refine ⟨hns, ?_⟩
  simp only [originPt]
  rw [Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.some.injEq]
  exact ⟨hx3, hy3⟩

lemma twoIsogenyFun_add_originPt (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    twoIsogenyFun a b hb hd (P + originPt a b hb hd) = twoIsogenyFun a b hb hd P := by
  rcases P with _ | ⟨x, y, h⟩
  · change twoIsogenyFun a b hb hd (0 + originPt a b hb hd) = 0
    rw [zero_add]
    simp [originPt, twoIsogenyFun]
  · by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := shortCurve_eq_zero_of_x_eq_zero h.1
      subst hy
      have hP : Affine.Point.some 0 0 h = originPt a b hb hd := rfl
      rw [hP, originPt_add_self]
      simp [originPt, twoIsogenyFun]
    · obtain ⟨h', hadd⟩ := add_originPt_x hb hd hx h
      rw [hadd]
      have hbx : b / x ≠ 0 := div_ne_zero hb hx
      simp only [twoIsogenyFun, dif_neg hx, dif_neg hbx, Affine.Point.some.injEq]
      constructor
      · field_simp
      · field_simp; ring

omit [DecidableEq F] in
lemma vieta_X3_Y3 {a b x₁ x₂ x₃ ℓ m : F}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hprod : x₁ * x₂ - b ≠ 0) (hm : m ≠ 0)
    (hℓ2 : ℓ ^ 2 = a + x₁ + x₂ + x₃)
    (h2ℓm : 2 * ℓ * m = b - x₁ * x₂ - x₂ * x₃ - x₃ * x₁)
    (hm2 : m ^ 2 = x₁ * x₂ * x₃) :
    let X₁ := x₁ + a + b / x₁
    let X₂ := x₂ + a + b / x₂
    let X₃ := x₃ + a + b / x₃
    let Y₁ := (ℓ * x₁ + m) * (x₁ ^ 2 - b) / x₁ ^ 2
    let L := (x₁ * x₂ * (x₁ * x₂ + b) * ℓ + b * (x₁ + x₂) * m) / (x₁ * x₂ * (x₁ * x₂ - b))
    X₃ = L ^ 2 - (-2 * a) - X₁ - X₂ ∧
      -(ℓ * x₃ + m) * (x₃ ^ 2 - b) / x₃ ^ 2 = -(L * (X₃ - X₁) + Y₁) := by
  intro X₁ X₂ X₃ Y₁ L
  have hsyz : (b - x₁ * x₂ - x₂ * x₃ - x₃ * x₁) ^ 2 -
      4 * (a + x₁ + x₂ + x₃) * (x₁ * x₂ * x₃) = 0 := by
    linear_combination
      -(2 * ℓ * m + (b - x₁ * x₂ - x₂ * x₃ - x₃ * x₁)) * h2ℓm +
      4 * m ^ 2 * hℓ2 +
      4 * (a + x₁ + x₂ + x₃) * hm2
  constructor
  · dsimp only [X₁, X₂, X₃, L]
    field_simp
    linear_combination
      -(x₁ ^ 2 * x₂ ^ 2 * (x₁ * x₂ + b) ^ 2 * x₃) * hℓ2 -
      (b * x₁ * x₂ * (x₁ + x₂) * (x₁ * x₂ + b) * x₃) * h2ℓm -
      (b ^ 2 * (x₁ + x₂) ^ 2 * x₃) * hm2 +
      b * x₁ ^ 2 * x₂ ^ 2 * hsyz
  · apply mul_left_cancel₀ hm
    dsimp only [X₁, X₃, Y₁, L]
    have h2 : (2 : F) ≠ 0 := by norm_num
    field_simp
    apply mul_left_cancel₀ h2
    clear hℓ2 hx₁ hx₂ hx₃ hprod hm hsyz h2
    grind

omit [DecidableEq F] in
lemma twoIsogeny_double_coords {a b x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxb : x ^ 2 ≠ b)
    (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    let X := y ^ 2 / x ^ 2
    let Y := y * (x ^ 2 - b) / x ^ 2
    let ℓ := (3 * x ^ 2 + 2 * a * x + b) / (2 * y)
    let x3 := ℓ ^ 2 - a - 2 * x
    let y3 := -(ℓ * (x3 - x) + y)
    let L := (3 * X ^ 2 + 2 * (-2 * a) * X + (a ^ 2 - 4 * b)) / (2 * Y)
    let X3 := L ^ 2 - (-2 * a) - 2 * X
    let Y3 := -(L * (X3 - X) + Y)
    x3 ≠ 0 ∧ y3 ^ 2 / x3 ^ 2 = X3 ∧ y3 * (x3 ^ 2 - b) / x3 ^ 2 = Y3 := by
  intro X Y ℓ x3 y3 L X3 Y3
  have hxb' : x ^ 2 - b ≠ 0 := sub_ne_zero.mpr hxb
  have h2 : (2 : F) ≠ 0 := by norm_num
  have hx3_eq : x3 = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
    dsimp only [x3, ℓ]
    field_simp
    linear_combination -(16 * a + 32 * x) * heq
  have hx3_ne : x3 ≠ 0 := by
    rw [hx3_eq]
    exact div_ne_zero (pow_ne_zero 2 hxb') (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
  let m : F := y - ℓ * x
  have hy_eq : y = ℓ * x + m := by dsimp [m]; ring
  have hy3_eq : y3 = -(ℓ * x3 + m) := by dsimp [y3, m]; ring
  have hℓ2 : ℓ ^ 2 = a + x + x + x3 := by dsimp [x3]; ring
  have h2ℓy : 2 * ℓ * y = 3 * x ^ 2 + 2 * a * x + b := by
    dsimp [ℓ]; field_simp
  have h2ℓm : 2 * ℓ * m = b - x * x - x * x3 - x3 * x := by
    have h1 : 2 * ℓ * (ℓ * x + m) = 3 * x ^ 2 + 2 * a * x + b := by rw [← hy_eq]; exact h2ℓy
    linear_combination h1 - 2 * x * hℓ2
  have hm2 : m ^ 2 = x * x * x3 := by
    have hP : x ^ 3 + a * x ^ 2 + b * x - (ℓ * x + m) ^ 2 = 0 := by
      rw [← hy_eq, heq, sub_self]
    linear_combination -hP + x ^ 2 * hℓ2 - x * h2ℓm
  have hm_ne : m ≠ 0 := by
    intro hm0
    rw [hm0, zero_pow (by norm_num : 2 ≠ 0)] at hm2
    exact mul_ne_zero (mul_ne_zero hx hx) hx3_ne hm2.symm
  have hX : X = x + a + b / x := by dsimp [X]; field_simp; linear_combination heq
  have heq₃ : y3 ^ 2 = x3 ^ 3 + a * x3 ^ 2 + b * x3 := by
    rw [hy3_eq]; linear_combination x3 ^ 2 * hℓ2 + x3 * h2ℓm + hm2
  have hX₃_target : y3 ^ 2 / x3 ^ 2 = x3 + a + b / x3 := by
    field_simp; linear_combination heq₃
  have hY_ne : Y ≠ 0 := div_ne_zero (mul_ne_zero hy hxb') (pow_ne_zero 2 hx)
  have hL : L = (x * x * (x * x + b) * ℓ + b * (x + x) * m) / (x * x * (x * x - b)) := by
    dsimp only [L, Y]
    rw [hX]
    have hxb2 : x * x - b ≠ 0 := by convert hxb' using 1; ring
    have hm_def : m = y - ℓ * x := rfl
    rw [hm_def]
    dsimp only [ℓ]
    field_simp
    linear_combination -4 * b * heq
  have hvieta := vieta_X3_Y3 hx hx hx3_ne (by convert hxb' using 1; ring) hm_ne hℓ2 h2ℓm hm2
  refine ⟨hx3_ne, ?_, ?_⟩
  · rw [hX₃_target]
    dsimp only [X3]
    rw [hL, hX]
    linear_combination hvieta.1
  · dsimp only [Y3, X3]
    rw [hL, hX]
    have hX3' : x3 + a + b / x3 =
        ((x * x * (x * x + b) * ℓ + b * (x + x) * m) / (x * x * (x * x - b))) ^ 2 - -2 * a -
          2 * (x + a + b / x) := by
      linear_combination hvieta.1
    rw [← hX3']
    have hY_eq : Y = (ℓ * x + m) * (x ^ 2 - b) / x ^ 2 := by dsimp [Y]; rw [hy_eq]
    rw [hY_eq, hy3_eq]
    exact hvieta.2

omit [DecidableEq F] in
lemma twoIsogeny_add_coords {a b x₁ y₁ x₂ y₂ : F}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx12 : x₁ ≠ x₂) (hprod : x₁ * x₂ ≠ b)
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ ^ 2 + b * x₁)
    (heq₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ ^ 2 + b * x₂) :
    let X₁ := y₁ ^ 2 / x₁ ^ 2
    let Y₁ := y₁ * (x₁ ^ 2 - b) / x₁ ^ 2
    let X₂ := y₂ ^ 2 / x₂ ^ 2
    let Y₂ := y₂ * (x₂ ^ 2 - b) / x₂ ^ 2
    let ℓ := (y₁ - y₂) / (x₁ - x₂)
    let x3 := ℓ ^ 2 - a - x₁ - x₂
    let y3 := -(ℓ * (x3 - x₁) + y₁)
    let L := (Y₁ - Y₂) / (X₁ - X₂)
    let X3 := L ^ 2 - (-2 * a) - X₁ - X₂
    let Y3 := -(L * (X3 - X₁) + Y₁)
    X₁ ≠ X₂ ∧ x3 ≠ 0 ∧ y3 ^ 2 / x3 ^ 2 = X3 ∧ y3 * (x3 ^ 2 - b) / x3 ^ 2 = Y3 := by
  intro X₁ Y₁ X₂ Y₂ ℓ x3 y3 L X3 Y3
  have hx12' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have hprod' : x₁ * x₂ - b ≠ 0 := sub_ne_zero.mpr hprod
  let m : F := y₁ - ℓ * x₁
  have hy₁ : y₁ = ℓ * x₁ + m := by dsimp [m]; ring
  have hy₂ : y₂ = ℓ * x₂ + m := by dsimp [m, ℓ]; field_simp; ring
  have hy₃ : y3 = -(ℓ * x3 + m) := by dsimp [y3, m]; ring
  have hℓ2 : ℓ ^ 2 = a + x₁ + x₂ + x3 := by dsimp [x3]; ring
  have hP₁ : x₁ ^ 3 + a * x₁ ^ 2 + b * x₁ - (ℓ * x₁ + m) ^ 2 = 0 := by
    rw [← hy₁, heq₁, sub_self]
  have hP₂ : x₂ ^ 3 + a * x₂ ^ 2 + b * x₂ - (ℓ * x₂ + m) ^ 2 = 0 := by
    rw [← hy₂, heq₂, sub_self]
  have h2ℓm : 2 * ℓ * m = b - x₁ * x₂ - x₂ * x3 - x3 * x₁ := by
    have hdiff : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a * (x₁ + x₂) + b -
        ℓ ^ 2 * (x₁ + x₂) - 2 * ℓ * m) = 0 := by
      linear_combination hP₁ - hP₂
    have hq := (mul_eq_zero.mp hdiff).resolve_left hx12'
    linear_combination -hq - (x₁ + x₂) * hℓ2
  have hm2 : m ^ 2 = x₁ * x₂ * x3 := by
    linear_combination -hP₁ + x₁ ^ 2 * hℓ2 - x₁ * h2ℓm
  have hm_ne : m ≠ 0 := by
    intro hm0
    have h0 : x₁ * y₂ - x₂ * y₁ = 0 := by rw [hy₁, hy₂, hm0]; ring
    have hsq : x₁ * x₂ * (x₂ - x₁) * (x₁ * x₂ - b) = 0 := by
      have h1 : (x₁ * y₂) ^ 2 - (x₂ * y₁) ^ 2 = 0 := by
        linear_combination (x₁ * y₂ + x₂ * y₁) * h0
      linear_combination h1 - x₁ ^ 2 * heq₂ + x₂ ^ 2 * heq₁
    rcases mul_eq_zero.mp hsq with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · rcases mul_eq_zero.mp h2 with rfl | rfl <;> contradiction
      · exact hx12 (sub_eq_zero.mp h2).symm
    · exact hprod' h1
  have hx3_ne : x3 ≠ 0 := by
    intro hx30
    rw [hx30, mul_zero] at hm2
    exact hm_ne (sq_eq_zero_iff.mp hm2)
  have hX₁ : X₁ = x₁ + a + b / x₁ := by dsimp [X₁]; field_simp; linear_combination heq₁
  have hX₂ : X₂ = x₂ + a + b / x₂ := by dsimp [X₂]; field_simp; linear_combination heq₂
  have heq₃ : y3 ^ 2 = x3 ^ 3 + a * x3 ^ 2 + b * x3 := by
    rw [hy₃]; linear_combination x3 ^ 2 * hℓ2 + x3 * h2ℓm + hm2
  have hX₃_target : y3 ^ 2 / x3 ^ 2 = x3 + a + b / x3 := by
    field_simp; linear_combination heq₃
  have hX_diff : X₁ - X₂ = (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) := by
    rw [hX₁, hX₂]; field_simp; ring
  have hX_ne : X₁ ≠ X₂ := by
    intro h
    have : (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) = 0 := by rw [← hX_diff, h, sub_self]
    exact div_ne_zero (mul_ne_zero hx12' hprod') (mul_ne_zero hx₁ hx₂) this
  have hL : L = (x₁ * x₂ * (x₁ * x₂ + b) * ℓ + b * (x₁ + x₂) * m) / (x₁ * x₂ * (x₁ * x₂ - b)) := by
    dsimp [L, Y₁, Y₂]
    rw [hX_diff, hy₁, hy₂]
    field_simp
    ring
  have hvieta := vieta_X3_Y3 hx₁ hx₂ hx3_ne hprod' hm_ne hℓ2 h2ℓm hm2
  refine ⟨hX_ne, hx3_ne, ?_, ?_⟩
  · rw [hX₃_target]
    dsimp only [X3]
    rw [hL, hX₁, hX₂]
    exact hvieta.1
  · dsimp only [Y3, X3]
    rw [hL, hX₁, hX₂]
    rw [← hvieta.1]
    have hY₁ : Y₁ = (ℓ * x₁ + m) * (x₁ ^ 2 - b) / x₁ ^ 2 := by dsimp [Y₁]; rw [hy₁]
    rw [hY₁, hy₃]
    exact hvieta.2

lemma twoIsogenyFun_add_self (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    twoIsogenyFun a b hb hd (P + P) =
      twoIsogenyFun a b hb hd P + twoIsogenyFun a b hb hd P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := shortCurve_eq_zero_of_x_eq_zero h.1
      subst hy
      have hP : Affine.Point.some 0 0 h = originPt a b hb hd := rfl
      rw [hP, originPt_add_self]
      simp [originPt, twoIsogenyFun]
    · by_cases hy : y = 0
      · subst hy
        rw [Affine.Point.add_self_of_Y_eq (by simp)]
        simp only [twoIsogenyFun, dif_neg hx]
        symm
        exact Affine.Point.add_self_of_Y_eq (by simp)
      · by_cases hxb : x ^ 2 = b
        · have hbx : b / x = x := by
            rw [div_eq_iff hx, ← hxb]; ring
          obtain ⟨h', hadd⟩ := add_originPt_x hb hd hx h
          have hxe : Affine.Point.some x y h = Affine.Point.some (b / x) (-b * y / x ^ 2) h' ∨
              Affine.Point.some x y h = -Affine.Point.some (b / x) (-b * y / x ^ 2) h' :=
            Affine.Point.X_eq_iff.mp hbx.symm
          rcases hxe with heq | heq
          · exfalso
            have hT : originPt a b hb hd = 0 := by
              have : Affine.Point.some x y h + originPt a b hb hd = Affine.Point.some x y h :=
                hadd.trans heq.symm
              simpa using this
            exact originPt_ne_zero a b hb hd hT
          · have h2P : Affine.Point.some x y h + Affine.Point.some x y h = originPt a b hb hd := by
              have h1 : Affine.Point.some x y h + originPt a b hb hd = -Affine.Point.some x y h := by
                rw [hadd, ← neg_eq_iff_eq_neg.mpr heq]
              have h2 : Affine.Point.some x y h + Affine.Point.some x y h = -originPt a b hb hd := by
                have := congrArg (fun Q ↦ Q + Affine.Point.some x y h - originPt a b hb hd) h1
                abel_nf at this ⊢
                exact this
              rw [h2, originPt_neg]
            rw [h2P]
            simp only [originPt, twoIsogenyFun, dif_neg hx]
            symm
            exact Affine.Point.add_self_of_Y_eq (by
              simp only [shortCurve_negY, hxb, sub_self, mul_zero, zero_div, neg_zero])
        · have hyneg : y ≠ (shortCurve a b).negY x y := by
            rw [shortCurve_negY]
            intro h0
            have h2y : (2 : F) * y = 0 := by linear_combination h0
            exact hy ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
          have hYne : y * (x ^ 2 - b) / x ^ 2 ≠
              (shortCurve (-2 * a) (a ^ 2 - 4 * b)).negY (y ^ 2 / x ^ 2) (y * (x ^ 2 - b) / x ^ 2) := by
            rw [shortCurve_negY]
            intro h0
            have h2Y : (2 : F) * (y * (x ^ 2 - b) / x ^ 2) = 0 := by linear_combination h0
            have hY0 := (mul_eq_zero.mp h2Y).resolve_left (by norm_num)
            exact div_ne_zero (mul_ne_zero hy (sub_ne_zero.mpr hxb)) (pow_ne_zero 2 hx) hY0
          have hcoords := twoIsogeny_double_coords hx hy hxb ((shortCurve_equation_iff a b x y).mp h.1)
          rcases hcoords with ⟨hx3_ne, hX3, hY3⟩
          rw [Affine.Point.add_self_of_Y_ne hyneg]
          simp only [twoIsogenyFun, dif_neg hx]
          rw [Affine.Point.add_self_of_Y_ne hYne]
          have hslope : (shortCurve a b).slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
            rw [Affine.slope_of_Y_ne rfl hyneg]
            simp
            ring
          have hSlope : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).slope
              (y ^ 2 / x ^ 2) (y ^ 2 / x ^ 2) (y * (x ^ 2 - b) / x ^ 2) (y * (x ^ 2 - b) / x ^ 2) =
              (3 * (y ^ 2 / x ^ 2) ^ 2 + 2 * (-2 * a) * (y ^ 2 / x ^ 2) + (a ^ 2 - 4 * b)) /
                (2 * (y * (x ^ 2 - b) / x ^ 2)) := by
            rw [Affine.slope_of_Y_ne rfl hYne]
            simp
            ring
          have haddX_eq : (shortCurve a b).addX x x ((shortCurve a b).slope x x y y) =
              ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x := by
            rw [hslope]; simp [Affine.addX]; ring
          have haddY_eq : (shortCurve a b).addY x x y ((shortCurve a b).slope x x y y) =
              -(((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) *
                ((((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x) - x) + y) := by
            rw [Affine.addY, Affine.negAddY, shortCurve_negY, haddX_eq, hslope]
          have hAddX_eq : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).addX (y ^ 2 / x ^ 2) (y ^ 2 / x ^ 2)
              ((shortCurve (-2 * a) (a ^ 2 - 4 * b)).slope (y ^ 2 / x ^ 2) (y ^ 2 / x ^ 2)
                (y * (x ^ 2 - b) / x ^ 2) (y * (x ^ 2 - b) / x ^ 2)) =
              ((3 * (y ^ 2 / x ^ 2) ^ 2 + 2 * (-2 * a) * (y ^ 2 / x ^ 2) + (a ^ 2 - 4 * b)) /
                (2 * (y * (x ^ 2 - b) / x ^ 2))) ^ 2 - (-2 * a) - 2 * (y ^ 2 / x ^ 2) := by
            rw [hSlope]; simp [Affine.addX]; ring
          have hAddY_eq : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).addY (y ^ 2 / x ^ 2) (y ^ 2 / x ^ 2)
              (y * (x ^ 2 - b) / x ^ 2)
              ((shortCurve (-2 * a) (a ^ 2 - 4 * b)).slope (y ^ 2 / x ^ 2) (y ^ 2 / x ^ 2)
                (y * (x ^ 2 - b) / x ^ 2) (y * (x ^ 2 - b) / x ^ 2)) =
              -(((3 * (y ^ 2 / x ^ 2) ^ 2 + 2 * (-2 * a) * (y ^ 2 / x ^ 2) + (a ^ 2 - 4 * b)) /
                (2 * (y * (x ^ 2 - b) / x ^ 2))) *
                ((((3 * (y ^ 2 / x ^ 2) ^ 2 + 2 * (-2 * a) * (y ^ 2 / x ^ 2) + (a ^ 2 - 4 * b)) /
                  (2 * (y * (x ^ 2 - b) / x ^ 2))) ^ 2 - (-2 * a) - 2 * (y ^ 2 / x ^ 2)) -
                  (y ^ 2 / x ^ 2)) + (y * (x ^ 2 - b) / x ^ 2)) := by
            rw [Affine.addY, Affine.negAddY, shortCurve_negY, hAddX_eq, hSlope]
          rw [dif_neg (by rw [haddX_eq]; exact hx3_ne)]
          simp only [Affine.Point.some.injEq]
          rw [haddX_eq, haddY_eq, hAddX_eq, hAddY_eq]
          exact ⟨hX3, hY3⟩

noncomputable def twoIsogenyHom (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve a b).Point →+ (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Point where
  toFun := twoIsogenyFun a b hb hd
  map_zero' := rfl
  map_add' P Q := by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · change twoIsogenyFun a b hb hd (0 + Q) = 0 + twoIsogenyFun a b hb hd Q
      rw [zero_add, zero_add]
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · change twoIsogenyFun a b hb hd (_ + 0) = twoIsogenyFun a b hb hd _ + 0
      rw [add_zero, add_zero]
    by_cases hx₁ : x₁ = 0
    · subst hx₁
      have hy₁ : y₁ = 0 := shortCurve_eq_zero_of_x_eq_zero h₁.1
      subst hy₁
      have hP : Affine.Point.some 0 0 h₁ = originPt a b hb hd := rfl
      rw [hP, add_comm, twoIsogenyFun_add_originPt]
      simp [originPt, twoIsogenyFun]
    by_cases hx₂ : x₂ = 0
    · subst hx₂
      have hy₂ : y₂ = 0 := shortCurve_eq_zero_of_x_eq_zero h₂.1
      subst hy₂
      have hQ : Affine.Point.some 0 0 h₂ = originPt a b hb hd := rfl
      rw [hQ, twoIsogenyFun_add_originPt]
      simp [originPt, twoIsogenyFun]
    by_cases hx12 : x₁ = x₂
    · rcases Affine.Point.X_eq_iff.mp hx12 with heq | heq
      · rw [heq]
        exact twoIsogenyFun_add_self a b hb hd _
      · rw [heq, neg_add_cancel, twoIsogenyFun_neg, neg_add_cancel]
        rfl
    · by_cases hprod : x₁ * x₂ = b
      · have hbx : b / x₁ = x₂ := by rw [div_eq_iff hx₁]; linear_combination -hprod
        obtain ⟨h', hadd⟩ := add_originPt_x hb hd hx₁ h₁
        have hxe : Affine.Point.some (b / x₁) (-b * y₁ / x₁ ^ 2) h' = Affine.Point.some x₂ y₂ h₂ ∨
            Affine.Point.some (b / x₁) (-b * y₁ / x₁ ^ 2) h' = -Affine.Point.some x₂ y₂ h₂ :=
          Affine.Point.X_eq_iff.mp hbx
        rcases hxe with heq | heq
        · have hQ : Affine.Point.some x₂ y₂ h₂ = Affine.Point.some x₁ y₁ h₁ + originPt a b hb hd :=
            heq.symm.trans hadd.symm
          rw [hQ, ← add_assoc, twoIsogenyFun_add_originPt, twoIsogenyFun_add_originPt,
            twoIsogenyFun_add_self]
        · have hQ : Affine.Point.some x₂ y₂ h₂ = -(Affine.Point.some x₁ y₁ h₁ + originPt a b hb hd) := by
            rw [hadd, neg_eq_iff_eq_neg.mp heq.symm]
          rw [hQ, twoIsogenyFun_neg, twoIsogenyFun_add_originPt, add_neg_cancel]
          have hsum : Affine.Point.some x₁ y₁ h₁ + -(Affine.Point.some x₁ y₁ h₁ + originPt a b hb hd) =
              originPt a b hb hd := by
            rw [neg_add, add_neg_cancel_left, originPt_neg]
          rw [hsum]
          simp [originPt, twoIsogenyFun]
      · have hcoords := twoIsogeny_add_coords hx₁ hx₂ hx12 hprod
          ((shortCurve_equation_iff a b x₁ y₁).mp h₁.1)
          ((shortCurve_equation_iff a b x₂ y₂).mp h₂.1)
        rcases hcoords with ⟨hXne, hx3_ne, hX3, hY3⟩
        rw [Affine.Point.add_of_X_ne hx12]
        simp only [twoIsogenyFun, dif_neg hx₁, dif_neg hx₂]
        rw [Affine.Point.add_of_X_ne hXne]
        have hslope : (shortCurve a b).slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
          Affine.slope_of_X_ne hx12
        have hSlope : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).slope
            (y₁ ^ 2 / x₁ ^ 2) (y₂ ^ 2 / x₂ ^ 2)
            (y₁ * (x₁ ^ 2 - b) / x₁ ^ 2) (y₂ * (x₂ ^ 2 - b) / x₂ ^ 2) =
            (y₁ * (x₁ ^ 2 - b) / x₁ ^ 2 - y₂ * (x₂ ^ 2 - b) / x₂ ^ 2) /
              (y₁ ^ 2 / x₁ ^ 2 - y₂ ^ 2 / x₂ ^ 2) :=
          Affine.slope_of_X_ne hXne
        have haddX_eq : (shortCurve a b).addX x₁ x₂ ((shortCurve a b).slope x₁ x₂ y₁ y₂) =
            ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - a - x₁ - x₂ := by
          rw [hslope]; simp [Affine.addX]
        have haddY_eq : (shortCurve a b).addY x₁ x₂ y₁ ((shortCurve a b).slope x₁ x₂ y₁ y₂) =
            -(((y₁ - y₂) / (x₁ - x₂)) *
              ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 - a - x₁ - x₂) - x₁) + y₁) := by
          rw [Affine.addY, Affine.negAddY, shortCurve_negY, haddX_eq, hslope]
        have hAddX_eq : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).addX
            (y₁ ^ 2 / x₁ ^ 2) (y₂ ^ 2 / x₂ ^ 2)
            ((shortCurve (-2 * a) (a ^ 2 - 4 * b)).slope
              (y₁ ^ 2 / x₁ ^ 2) (y₂ ^ 2 / x₂ ^ 2)
              (y₁ * (x₁ ^ 2 - b) / x₁ ^ 2) (y₂ * (x₂ ^ 2 - b) / x₂ ^ 2)) =
            ((y₁ * (x₁ ^ 2 - b) / x₁ ^ 2 - y₂ * (x₂ ^ 2 - b) / x₂ ^ 2) /
              (y₁ ^ 2 / x₁ ^ 2 - y₂ ^ 2 / x₂ ^ 2)) ^ 2 - (-2 * a) -
              (y₁ ^ 2 / x₁ ^ 2) - (y₂ ^ 2 / x₂ ^ 2) := by
          rw [hSlope]; simp [Affine.addX]
        have hAddY_eq : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).addY
            (y₁ ^ 2 / x₁ ^ 2) (y₂ ^ 2 / x₂ ^ 2) (y₁ * (x₁ ^ 2 - b) / x₁ ^ 2)
            ((shortCurve (-2 * a) (a ^ 2 - 4 * b)).slope
              (y₁ ^ 2 / x₁ ^ 2) (y₂ ^ 2 / x₂ ^ 2)
              (y₁ * (x₁ ^ 2 - b) / x₁ ^ 2) (y₂ * (x₂ ^ 2 - b) / x₂ ^ 2)) =
            -(((y₁ * (x₁ ^ 2 - b) / x₁ ^ 2 - y₂ * (x₂ ^ 2 - b) / x₂ ^ 2) /
                (y₁ ^ 2 / x₁ ^ 2 - y₂ ^ 2 / x₂ ^ 2)) *
              ((((y₁ * (x₁ ^ 2 - b) / x₁ ^ 2 - y₂ * (x₂ ^ 2 - b) / x₂ ^ 2) /
                  (y₁ ^ 2 / x₁ ^ 2 - y₂ ^ 2 / x₂ ^ 2)) ^ 2 - (-2 * a) -
                  (y₁ ^ 2 / x₁ ^ 2) - (y₂ ^ 2 / x₂ ^ 2)) - (y₁ ^ 2 / x₁ ^ 2)) +
              (y₁ * (x₁ ^ 2 - b) / x₁ ^ 2)) := by
          rw [Affine.addY, Affine.negAddY, shortCurve_negY, hAddX_eq, hSlope]
        rw [dif_neg (by rw [haddX_eq]; exact hx3_ne)]
        simp only [Affine.Point.some.injEq]
        rw [haddX_eq, haddY_eq, hAddX_eq, hAddY_eq]
        exact ⟨hX3, hY3⟩

lemma twoIsogenyHom_apply (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    twoIsogenyHom a b hb hd P = twoIsogenyFun a b hb hd P := rfl

noncomputable def scaleVC (F : Type*) [Field F] [CharZero F] : VariableChange F :=
  ⟨(Units.mk0 (2 : F) (by norm_num))⁻¹, 0, 0, 0⟩

omit [DecidableEq F] in
lemma scaleVC_shortCurve (a b : F) :
    ((scaleVC F) • ((shortCurve a b) : WeierstrassCurve F)).toAffine =
      shortCurve (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) := by
  ext <;> simp [scaleVC, variableChange_def] <;> ring

noncomputable def dualTwoIsogenyHom (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Point →+ (shortCurve a b).Point :=
  haveI : (shortCurve a b).IsElliptic := shortCurve_isElliptic hb hd
  have hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have h16 : (16 : F) ≠ 0 := by norm_num
    convert mul_ne_zero h16 hb using 1; ring
  (vcHomOfEq (scaleVC F) (scaleVC_shortCurve a b)).comp
    (twoIsogenyHom (-2 * a) (a ^ 2 - 4 * b) hd hd')

lemma dualTwoIsogenyHom_comp (a b : F) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    dualTwoIsogenyHom a b hb hd (twoIsogenyHom a b hb hd P) = P + P := by
  have : (shortCurve a b).IsElliptic := shortCurve_isElliptic hb hd
  rcases P with _ | ⟨x, y, h⟩
  · change dualTwoIsogenyHom a b hb hd (twoIsogenyHom a b hb hd 0) = 0 + 0
    simp only [map_zero, add_zero]
  · by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := shortCurve_eq_zero_of_x_eq_zero h.1
      subst hy
      rw [twoIsogenyHom_apply]
      simp only [twoIsogenyFun, dite_true, map_zero]
      exact (Affine.Point.add_self_of_Y_eq (W := shortCurve a b) (x₁ := 0) (y₁ := 0) (by simp)).symm
    · by_cases hy : y = 0
      · subst hy
        rw [dualTwoIsogenyHom, AddMonoidHom.comp_apply, twoIsogenyHom_apply, twoIsogenyHom_apply]
        simp only [twoIsogenyFun, dif_neg hx, zero_pow (by norm_num : 2 ≠ 0), zero_div,
          dite_true, map_zero]
        exact (Affine.Point.add_self_of_Y_eq (W := shortCurve a b) (x₁ := x) (y₁ := 0) (by simp)).symm
      · have hXne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        have hyneg : y ≠ (shortCurve a b).negY x y := by
          rw [shortCurve_negY]
          intro h0
          have h2y : (2 : F) * y = 0 := by linear_combination h0
          exact hy ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
        rw [Affine.Point.add_self_of_Y_ne hyneg]
        rw [dualTwoIsogenyHom, AddMonoidHom.comp_apply, twoIsogenyHom_apply, twoIsogenyHom_apply]
        simp only [twoIsogenyFun, dif_neg hx, dif_neg hXne]
        rw [vcHomOfEq_some]
        simp only [Affine.Point.some.injEq, scaleVC, Units.val_inv_eq_inv_val, Units.val_mk0,
          add_zero, zero_mul, mul_zero]
        have hslope : (shortCurve a b).slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
          rw [Affine.slope_of_Y_ne rfl hyneg]
          simp
          ring
        have haddX : (shortCurve a b).addX x x ((shortCurve a b).slope x x y y) =
            ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x := by
          rw [hslope]; simp [Affine.addX]; ring
        have haddY : (shortCurve a b).addY x x y ((shortCurve a b).slope x x y y) =
            -(((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) *
              ((((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x) - x) + y) := by
          rw [Affine.addY, Affine.negAddY, shortCurve_negY, haddX, hslope]
        rw [haddX, haddY]
        have heq := (shortCurve_equation_iff a b x y).mp h.1
        have hden : ((3 * x ^ 2 + 2 * a * x + b) / (2 * y)) ^ 2 - a - 2 * x =
            (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
          field_simp
          linear_combination -(16 * a + 32 * x) * heq
        constructor
        · rw [hden]
          field_simp
          ring
        · rw [hden]
          field_simp
          clear hb hd h hx hy hXne hyneg hslope haddX haddY hden
          grind

lemma baseChange_shortCurve (a b : ℚ) :
    (shortCurve a b).baseChange (AlgebraicClosure ℚ) =
      shortCurve (algebraMap ℚ (AlgebraicClosure ℚ) a) (algebraMap ℚ (AlgebraicClosure ℚ) b) := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma baseChange_shortCurve_dual (a b : ℚ) :
    (shortCurve (-2 * a) (a ^ 2 - 4 * b)).baseChange (AlgebraicClosure ℚ) =
      shortCurve (-2 * algebraMap ℚ (AlgebraicClosure ℚ) a)
        ((algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 - 4 * algebraMap ℚ (AlgebraicClosure ℚ) b) := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

noncomputable def twoIsogenyBC [DecidableEq (AlgebraicClosure ℚ)] (a b : ℚ)
    (hb : (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0)
    (hd : (algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 - 4 * (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0) :
    ((shortCurve a b).baseChange (AlgebraicClosure ℚ)).Point →+
      ((shortCurve (-2 * a) (a ^ 2 - 4 * b)).baseChange (AlgebraicClosure ℚ)).Point :=
  (pointCast (baseChange_shortCurve_dual a b).symm).comp
    ((twoIsogenyHom (algebraMap ℚ (AlgebraicClosure ℚ) a) (algebraMap ℚ (AlgebraicClosure ℚ) b) hb hd).comp
      (pointCast (baseChange_shortCurve a b)))

noncomputable def dualTwoIsogenyBC [DecidableEq (AlgebraicClosure ℚ)] (a b : ℚ)
    (hb : (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0)
    (hd : (algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 - 4 * (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0) :
    ((shortCurve (-2 * a) (a ^ 2 - 4 * b)).baseChange (AlgebraicClosure ℚ)).Point →+
      ((shortCurve a b).baseChange (AlgebraicClosure ℚ)).Point :=
  (pointCast (baseChange_shortCurve a b).symm).comp
    ((dualTwoIsogenyHom (algebraMap ℚ (AlgebraicClosure ℚ) a) (algebraMap ℚ (AlgebraicClosure ℚ) b) hb hd).comp
      (pointCast (baseChange_shortCurve_dual a b)))

lemma dualTwoIsogenyBC_comp [DecidableEq (AlgebraicClosure ℚ)] (a b : ℚ)
    (hb : (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0)
    (hd : (algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 - 4 * (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0)
    (P : ((shortCurve a b).baseChange (AlgebraicClosure ℚ)).Point) :
    dualTwoIsogenyBC a b hb hd (twoIsogenyBC a b hb hd P) = P + P := by
  simp only [dualTwoIsogenyBC, twoIsogenyBC, AddMonoidHom.comp_apply]
  rw [pointCast_symm_apply, dualTwoIsogenyHom_comp, map_add, pointCast_symm_apply]

lemma twoIsogenyBC_galois [DecidableEq (AlgebraicClosure ℚ)] (a b : ℚ)
    (hb : (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0)
    (hd : (algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 - 4 * (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0)
    (σ : Field.absoluteGaloisGroup ℚ)
    (P : ((shortCurve a b).baseChange (AlgebraicClosure ℚ)).Point) :
    twoIsogenyBC a b hb hd (Affine.Point.map σ.toAlgHom P) =
      Affine.Point.map σ.toAlgHom (twoIsogenyBC a b hb hd P) := by
  rcases P with _ | ⟨x, y, h⟩
  · change twoIsogenyBC a b hb hd (Affine.Point.map σ.toAlgHom 0) =
      Affine.Point.map σ.toAlgHom (twoIsogenyBC a b hb hd 0)
    simp only [map_zero]
  · simp only [twoIsogenyBC, AddMonoidHom.comp_apply, Affine.Point.map_some, pointCast_some,
      twoIsogenyHom_apply]
    by_cases hx : x = 0
    · subst hx
      simp only [twoIsogenyFun, map_zero, dite_true]
    · have hσx : σ.toAlgHom x ≠ 0 := by
        intro h0
        exact hx (σ.toAlgHom.injective (h0.trans (map_zero _).symm))
      simp only [twoIsogenyFun, dif_neg hσx, dif_neg hx, pointCast_some, Affine.Point.map_some]
      simp [map_div₀, map_mul, map_sub, map_pow]

lemma dualTwoIsogenyBC_galois [DecidableEq (AlgebraicClosure ℚ)] (a b : ℚ)
    (hb : (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0)
    (hd : (algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 - 4 * (algebraMap ℚ (AlgebraicClosure ℚ) b) ≠ 0)
    (σ : Field.absoluteGaloisGroup ℚ)
    (Q : ((shortCurve (-2 * a) (a ^ 2 - 4 * b)).baseChange (AlgebraicClosure ℚ)).Point) :
    dualTwoIsogenyBC a b hb hd (Affine.Point.map σ.toAlgHom Q) =
      Affine.Point.map σ.toAlgHom (dualTwoIsogenyBC a b hb hd Q) := by
  have : (shortCurve (algebraMap ℚ (AlgebraicClosure ℚ) a)
      (algebraMap ℚ (AlgebraicClosure ℚ) b)).IsElliptic := shortCurve_isElliptic hb hd
  rcases Q with _ | ⟨x, y, h⟩
  · change dualTwoIsogenyBC a b hb hd (Affine.Point.map σ.toAlgHom 0) =
      Affine.Point.map σ.toAlgHom (dualTwoIsogenyBC a b hb hd 0)
    simp only [map_zero]
  · simp only [dualTwoIsogenyBC, dualTwoIsogenyHom, AddMonoidHom.comp_apply,
      Affine.Point.map_some, pointCast_some, twoIsogenyHom_apply]
    by_cases hx : x = 0
    · subst hx
      simp only [twoIsogenyFun, map_zero, dite_true]
    · have hσx : σ.toAlgHom x ≠ 0 := by
        intro h0
        exact hx (σ.toAlgHom.injective (h0.trans (map_zero _).symm))
      simp only [twoIsogenyFun, dif_neg hσx, dif_neg hx]
      rw [vcHomOfEq_some, vcHomOfEq_some, pointCast_some, pointCast_some, Affine.Point.map_some]
      simp [scaleVC, Units.val_inv_eq_inv_val, Units.val_mk0,
        map_mul, map_div₀, map_sub, map_pow, map_inv₀, map_ofNat]

end TwoIsogeny

section ReductionAndTwoTorsion

lemma two_smul_eq_zero_iff_y_eq_zero {W : Affine ℚ} (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    {x y : ℚ} (h : W.Nonsingular x y) :
    (2 : ℕ) • Affine.Point.some x y h = 0 ↔ y = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [Affine.negY, ha₁, ha₃, zero_mul, sub_zero, true_and]
  constructor <;> intro hy <;> linarith

lemma exists_short_model_of_full_two_torsion (E : Affine ℚ) [E.IsElliptic]
    (hfull : ∃ x y : E.Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) :
    ∃ (C : VariableChange ℚ) (a b : ℚ), b < 0 ∧
      (C • (E : WeierstrassCurve ℚ)).toAffine = shortCurve a b := by
  let C₁ : VariableChange ℚ := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩
  let E₁ : Affine ℚ := (C₁ • (E : WeierstrassCurve ℚ)).toAffine
  have hE₁_ell : E₁.IsElliptic := by dsimp [E₁]; infer_instance
  have hE₁_a₁ : E₁.a₁ = 0 := by
    change (C₁ • (E : WeierstrassCurve ℚ)).a₁ = 0
    simp [C₁, variableChange_a₁]; ring
  have hE₁_a₃ : E₁.a₃ = 0 := by
    change (C₁ • (E : WeierstrassCurve ℚ)).a₃ = 0
    simp [C₁, variableChange_a₃]; ring
  rcases hfull with ⟨P₁, P₂, hP₁0, hP₂0, hP₁₂, h2P₁, h2P₂⟩
  let e : E.Point →+ E₁.Point := vcHomOfEqSymm (W := E) (W' := E₁) C₁ rfl
  let Q₁ : E₁.Point := e P₁
  let Q₂ : E₁.Point := e P₂
  have he_inj : Function.Injective e := fun p q hpq ↦ by
    have h1 := congrArg (vcHomOfEq C₁ (rfl : (C₁ • (E : WeierstrassCurve ℚ)).toAffine = E₁)) hpq
    have hp : vcHomOfEq C₁ (rfl : (C₁ • (E : WeierstrassCurve ℚ)).toAffine = E₁) (e p) = p :=
      vcHomOfEq_apply_symm C₁ rfl p
    have hq : vcHomOfEq C₁ (rfl : (C₁ • (E : WeierstrassCurve ℚ)).toAffine = E₁) (e q) = q :=
      vcHomOfEq_apply_symm C₁ rfl q
    rwa [hp, hq] at h1
  have hQ₁0 : Q₁ ≠ 0 := fun h ↦ hP₁0 (he_inj (h.trans (map_zero e).symm))
  have hQ₂0 : Q₂ ≠ 0 := fun h ↦ hP₂0 (he_inj (h.trans (map_zero e).symm))
  have hQ₁₂ : Q₁ ≠ Q₂ := fun h ↦ hP₁₂ (he_inj h)
  have h2Q₁ : (2 : ℕ) • Q₁ = 0 := by
    dsimp only [Q₁]
    rw [← map_nsmul e 2 P₁, h2P₁, map_zero]
  have h2Q₂ : (2 : ℕ) • Q₂ = 0 := by
    dsimp only [Q₂]
    rw [← map_nsmul e 2 P₂, h2P₂, map_zero]
  rcases Q₁ with _ | ⟨x₁, y₁, h₁⟩
  · exact (hQ₁0 rfl).elim
  rcases Q₂ with _ | ⟨x₂, y₂, h₂⟩
  · exact (hQ₂0 rfl).elim
  have hy₁ : y₁ = 0 := (two_smul_eq_zero_iff_y_eq_zero hE₁_a₁ hE₁_a₃ h₁).mp h2Q₁
  have hy₂ : y₂ = 0 := (two_smul_eq_zero_iff_y_eq_zero hE₁_a₁ hE₁_a₃ h₂).mp h2Q₂
  subst hy₁ hy₂
  have hx12 : x₁ ≠ x₂ := fun h ↦ hQ₁₂ (by subst h; rfl)
  have hf₁ : x₁ ^ 3 + E₁.a₂ * x₁ ^ 2 + E₁.a₄ * x₁ + E₁.a₆ = 0 := by
    have := (Affine.equation_iff (W := E₁) x₁ 0).mp h₁.1
    linarith
  have hf₂ : x₂ ^ 3 + E₁.a₂ * x₂ ^ 2 + E₁.a₄ * x₂ + E₁.a₆ = 0 := by
    have := (Affine.equation_iff (W := E₁) x₂ 0).mp h₂.1
    linarith
  let x₃ : ℚ := -E₁.a₂ - x₁ - x₂
  have ha₂_eq : E₁.a₂ = -(x₁ + x₂ + x₃) := by dsimp [x₃]; ring
  have ha₄_eq : E₁.a₄ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁ := by
    have hdiff : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + E₁.a₂ * (x₁ + x₂) + E₁.a₄) = 0 := by
      linear_combination hf₁ - hf₂
    have hq := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx12)
    linear_combination hq - (x₁ + x₂) * ha₂_eq
  have ha₆_eq : E₁.a₆ = -(x₁ * x₂ * x₃) := by
    linear_combination hf₁ - x₁ ^ 2 * ha₂_eq - x₁ * ha₄_eq
  have hΔ : E₁.Δ = 16 * (x₁ - x₂) ^ 2 * (x₂ - x₃) ^ 2 * (x₃ - x₁) ^ 2 := by
    simp only [Δ, b₂, b₄, b₆, b₈, hE₁_a₁, hE₁_a₃, ha₂_eq, ha₄_eq, ha₆_eq]
    ring
  have hΔ_ne : E₁.Δ ≠ 0 := by
    have := (isElliptic_iff E₁).mp hE₁_ell
    exact isUnit_iff_ne_zero.mp this
  rw [hΔ] at hΔ_ne
  have hx23 : x₂ ≠ x₃ := fun h ↦ hΔ_ne (by rw [h, sub_self]; ring)
  have hx31 : x₃ ≠ x₁ := fun h ↦ hΔ_ne (by rw [h, sub_self]; ring)
  have hmid : ∃ r r_lo r_hi : ℚ, r_lo < r ∧ r < r_hi ∧
      x₁ + x₂ + x₃ = r_lo + r + r_hi ∧
      x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = r_lo * r + r * r_hi + r_hi * r_lo ∧
      x₁ * x₂ * x₃ = r_lo * r * r_hi := by
    rcases lt_or_gt_of_ne hx12 with h12 | h21
    · rcases lt_or_gt_of_ne hx23 with h23 | h32
      · exact ⟨x₂, x₁, x₃, h12, h23, by ring, by ring, by ring⟩
      · rcases lt_or_gt_of_ne hx31 with h31 | h13
        · exact ⟨x₁, x₃, x₂, h31, h12, by ring, by ring, by ring⟩
        · exact ⟨x₃, x₁, x₂, h13, h32, by ring, by ring, by ring⟩
    · rcases lt_or_gt_of_ne hx31 with h31 | h13
      · rcases lt_or_gt_of_ne hx23 with h23 | h32
        · exact ⟨x₃, x₂, x₁, h23, h31, by ring, by ring, by ring⟩
        · exact ⟨x₂, x₃, x₁, h32, h21, by ring, by ring, by ring⟩
      · exact ⟨x₁, x₂, x₃, h21, h13, by ring, by ring, by ring⟩
  rcases hmid with ⟨r, r_lo, r_hi, hlo, hhi, hsum, hprod2, hprod3⟩
  let C₂ : VariableChange ℚ := ⟨1, r, 0, 0⟩
  refine ⟨C₂ * C₁, -(r_lo - r + (r_hi - r)), (r_lo - r) * (r_hi - r), ?_, ?_⟩
  · nlinarith
  · rw [mul_smul]
    change (C₂ • (E₁ : WeierstrassCurve ℚ)).toAffine = _
    ext <;> simp only [C₂, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, inv_one, Units.val_one, hE₁_a₁, hE₁_a₃,
      ha₂_eq, ha₄_eq, ha₆_eq, hsum, hprod2, hprod3] <;> ring

lemma not_two_distinct_two_torsion_of_neg {a b : ℚ} (hb : b < 0) :
    ¬ ∃ x y : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Point,
      x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0 := by
  rintro ⟨P, Q, hP0, hQ0, hPQ, h2P, h2Q⟩
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact hP0 rfl
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact hQ0 rfl
  have hy₁ : y₁ = 0 := (two_smul_eq_zero_iff_y_eq_zero rfl rfl h₁).mp h2P
  have hy₂ : y₂ = 0 := (two_smul_eq_zero_iff_y_eq_zero rfl rfl h₂).mp h2Q
  subst hy₁ hy₂
  have heq₁ : x₁ * ((x₁ - a) ^ 2 - 4 * b) = 0 := by
    have := (shortCurve_equation_iff (-2 * a) (a ^ 2 - 4 * b) x₁ 0).mp h₁.1
    linarith
  have heq₂ : x₂ * ((x₂ - a) ^ 2 - 4 * b) = 0 := by
    have := (shortCurve_equation_iff (-2 * a) (a ^ 2 - 4 * b) x₂ 0).mp h₂.1
    linarith
  have hx₁ : x₁ = 0 := (mul_eq_zero.mp heq₁).resolve_right (by nlinarith)
  have hx₂ : x₂ = 0 := (mul_eq_zero.mp heq₂).resolve_right (by nlinarith)
  subst hx₁ hx₂
  exact hPQ rfl

end ReductionAndTwoTorsion

end OMA.H1Proof

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3.H1 := by
  intro E hE hfull
  obtain ⟨C, a, b, hb, hC⟩ := OMA.H1Proof.exists_short_model_of_full_two_torsion E hfull
  have hb_ne : b ≠ 0 := ne_of_lt hb
  have hd_ne : a ^ 2 - 4 * b ≠ 0 := by nlinarith
  let V : WeierstrassCurve.Affine ℚ := OMA.H1Proof.shortCurve (-2 * a) (a ^ 2 - 4 * b)
  have hV : V.IsElliptic := OMA.H1Proof.shortCurve_isElliptic hd_ne (by nlinarith)
  refine ⟨V, hV, OMA.H1Proof.not_two_distinct_two_torsion_of_neg hb, ?_⟩
  classical
  let E₀ : WeierstrassCurve.Affine ℚ := OMA.H1Proof.shortCurve a b
  have : (E.baseChange (AlgebraicClosure ℚ)).IsElliptic := OMA.H1Proof.isElliptic_baseChange E
  have hC_bc : ((C.baseChange (AlgebraicClosure ℚ)) •
      ((E.baseChange (AlgebraicClosure ℚ)) : WeierstrassCurve (AlgebraicClosure ℚ))).toAffine =
      E₀.baseChange (AlgebraicClosure ℚ) := by
    change ((C.map (algebraMap ℚ (AlgebraicClosure ℚ))) •
      ((E : WeierstrassCurve ℚ).map (algebraMap ℚ (AlgebraicClosure ℚ)))).toAffine =
      ((E₀ : WeierstrassCurve ℚ).map (algebraMap ℚ (AlgebraicClosure ℚ))).toAffine
    rw [WeierstrassCurve.map_variableChange]
    have hC' : C • (E : WeierstrassCurve ℚ) = (E₀ : WeierstrassCurve ℚ) := hC
    rw [hC']
  have hb_alg : algebraMap ℚ (AlgebraicClosure ℚ) b ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mpr hb_ne
  have hd_alg : (algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 -
      4 * algebraMap ℚ (AlgebraicClosure ℚ) b ≠ 0 := by
    have hmap : (algebraMap ℚ (AlgebraicClosure ℚ) a) ^ 2 -
        4 * algebraMap ℚ (AlgebraicClosure ℚ) b =
        algebraMap ℚ (AlgebraicClosure ℚ) (a ^ 2 - 4 * b) := by
      simp only [map_sub, map_pow, map_mul, map_ofNat]
    rw [hmap]
    exact (map_ne_zero_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mpr hd_ne
  let toE₀ : (E.baseChange (AlgebraicClosure ℚ)).Point →+ (E₀.baseChange (AlgebraicClosure ℚ)).Point :=
    OMA.H1Proof.vcHomOfEqSymm (C.baseChange (AlgebraicClosure ℚ)) hC_bc
  let fromE₀ : (E₀.baseChange (AlgebraicClosure ℚ)).Point →+ (E.baseChange (AlgebraicClosure ℚ)).Point :=
    OMA.H1Proof.vcHomOfEq (C.baseChange (AlgebraicClosure ℚ)) hC_bc
  let φ₀ : (E₀.baseChange (AlgebraicClosure ℚ)).Point →+ (V.baseChange (AlgebraicClosure ℚ)).Point :=
    OMA.H1Proof.twoIsogenyBC a b hb_alg hd_alg
  let ψ₀ : (V.baseChange (AlgebraicClosure ℚ)).Point →+ (E₀.baseChange (AlgebraicClosure ℚ)).Point :=
    OMA.H1Proof.dualTwoIsogenyBC a b hb_alg hd_alg
  have hfromE₀_gal : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : (E₀.baseChange (AlgebraicClosure ℚ)).Point),
      fromE₀ (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom (fromE₀ P) :=
    fun σ P ↦ OMA.H1Proof.vcHomOfEq_galois C hC_bc σ P
  have htoE₀_gal : ∀ (σ : Field.absoluteGaloisGroup ℚ)
      (P : (E.baseChange (AlgebraicClosure ℚ)).Point),
      toE₀ (WeierstrassCurve.Affine.Point.map σ.toAlgHom P) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom (toE₀ P) := fun σ P ↦ by
    have h1 := congrArg toE₀ (hfromE₀_gal σ (toE₀ P))
    have hleft : toE₀ (fromE₀ (WeierstrassCurve.Affine.Point.map σ.toAlgHom (toE₀ P))) =
        WeierstrassCurve.Affine.Point.map σ.toAlgHom (toE₀ P) :=
      OMA.H1Proof.vcHomOfEq_symm_apply (C.baseChange (AlgebraicClosure ℚ)) hC_bc _
    have hright : fromE₀ (toE₀ P) = P :=
      OMA.H1Proof.vcHomOfEq_apply_symm (C.baseChange (AlgebraicClosure ℚ)) hC_bc P
    rw [hleft, hright] at h1
    exact h1.symm
  refine OMA.H1Proof.sha_maps_of_isogeny (φ₀.comp toE₀) (fromE₀.comp ψ₀) ?_ ?_ ?_
  · intro σ P
    simp only [AddMonoidHom.comp_apply]
    rw [htoE₀_gal σ P]
    exact OMA.H1Proof.twoIsogenyBC_galois a b hb_alg hd_alg σ (toE₀ P)
  · intro σ Q
    simp only [AddMonoidHom.comp_apply]
    rw [OMA.H1Proof.dualTwoIsogenyBC_galois a b hb_alg hd_alg σ Q]
    exact hfromE₀_gal σ (ψ₀ Q)
  · intro P
    simp only [AddMonoidHom.comp_apply]
    have hcomp : ψ₀ (φ₀ (toE₀ P)) = toE₀ P + toE₀ P :=
      OMA.H1Proof.dualTwoIsogenyBC_comp a b hb_alg hd_alg (toE₀ P)
    rw [hcomp, map_add]
    have hinv : fromE₀ (toE₀ P) = P :=
      OMA.H1Proof.vcHomOfEq_apply_symm (C.baseChange (AlgebraicClosure ℚ)) hC_bc P
    rw [hinv]
