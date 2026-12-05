import OMAStatements.S_mo_278079

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonoidalLeftAction

universe v

namespace OMA.S_mo_278079
section Geometry

variable {k : Type v} [Field k] [IsAlgClosed k]

private lemma pointOn (X : OverField k) [LocallyOfFiniteType X.hom]
    (x : X.left) (hx : IsClosed {x}) :
    ∃ p : Points X, p.left (IsLocalRing.closedPoint k) = x := by
  exact ⟨Over.homMk (pointOfClosedPoint X.hom x hx)
    (pointOfClosedPoint_comp X.hom x hx), pointOfClosedPoint_apply ..⟩

private lemma morphism_ext_points {X Z : OverField k}
    [IsReduced X.left] [LocallyOfFiniteType X.hom] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom] {f g : X ⟶ Z}
    (h : ∀ p : Points X, p ≫ f = p ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  have : LocallyOfFiniteType (f.left ≫ Z.hom) := f.w.symm ▸ inferInstance
  refine ext_of_apply_eq Z.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ (f.w.trans g.w.symm)
  intro x _ hx
  obtain ⟨p, hp⟩ := pointOn X x hx
  have he := congrArg (fun z : Points Z ↦ z.left (IsLocalRing.closedPoint k)) (h p)
  change f.left (p.left (IsLocalRing.closedPoint k)) =
    g.left (p.left (IsLocalRing.closedPoint k)) at he
  rwa [hp] at he

private lemma closedPoint_of_constructible {T : Type*} [TopologicalSpace T] [JacobsonSpace T]
    {S : Set T} (hs : IsConstructible S) (hne : S.Nonempty) :
    (S ∩ closedPoints T).Nonempty := by
  let C (U : Set T) := ∀ x ∈ U, ∃ V : Set T, x ∈ V ∧ V ⊆ U ∧ IsLocallyClosed V
  have H : C S ∧ C Sᶜ := by
    clear hne
    induction hs using IsConstructible.empty_union_induction with
    | open_retrocompact U ho _ =>
      exact ⟨fun x hx ↦ ⟨U, hx, Set.Subset.rfl, ho.isLocallyClosed⟩,
        fun x hx ↦ ⟨Uᶜ, hx, Set.Subset.rfl, ho.isClosed_compl.isLocallyClosed⟩⟩
    | union U _ V _ hU hV =>
      constructor
      · intro x hx
        rcases hx with hx | hx
        · obtain ⟨W, hxW, hWU, hW⟩ := hU.1 x hx
          exact ⟨W, hxW, hWU.trans Set.subset_union_left, hW⟩
        · obtain ⟨W, hxW, hWV, hW⟩ := hV.1 x hx
          exact ⟨W, hxW, hWV.trans Set.subset_union_right, hW⟩
      · rw [Set.compl_union]
        intro x hx
        obtain ⟨W, hxW, hWU, hW⟩ := hU.2 x hx.1
        obtain ⟨W', hxW', hWV, hW'⟩ := hV.2 x hx.2
        exact ⟨W ∩ W', ⟨hxW, hxW'⟩, fun y hy ↦ ⟨hWU hy.1, hWV hy.2⟩, hW.inter hW'⟩
    | compl U _ hU =>
      exact ⟨hU.2, by simpa only [compl_compl] using hU.1⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, hxV, hVS, hV⟩ := H.1 x hx
  exact (nonempty_inter_closedPoints ⟨x, hxV⟩ hV).mono
    (Set.inter_subset_inter_left _ hVS)

omit [IsAlgClosed k] in
private lemma finiteType_over {X Z : OverField k} [LocallyOfFiniteType X.hom]
    (f : X ⟶ Z) : LocallyOfFiniteType f.left := by
  let : LocallyOfFiniteType (f.left ≫ Z.hom) := f.w.symm ▸ inferInstance
  exact locallyOfFiniteType_of_comp f.left Z.hom

omit [IsAlgClosed k] in
private lemma quasiCompact_over {X Z : OverField k} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] (f : X ⟶ Z) : QuasiCompact f.left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  exact quasiCompact_of_noetherianSpace_source _

/-- Chevalley and the Jacobson property promote surjectivity on rational points. -/
private lemma surjective_of_points {X Z : OverField k} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (f : X ⟶ Z) (hf : Function.Surjective (fun p : Points X ↦ p ≫ f)) :
    Surjective f.left := by
  let := finiteType_over f
  let := quasiCompact_over f
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  have : AlgebraicGeometry.IsNoetherian Z.left := {}
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  apply (surjective_iff _).mpr
  by_contra hs
  have hc : IsConstructible (Set.range f.left) := by
    rw [← Set.image_univ]
    exact f.left.isConstructible_image IsConstructible.univ
  have hn : (Set.range f.left)ᶜ.Nonempty := by simpa [Function.Surjective, Set.nonempty_def] using hs
  obtain ⟨z, hz, hzc⟩ := closedPoint_of_constructible hc.compl hn
  obtain ⟨p, hp⟩ := pointOn Z z hzc
  obtain ⟨q, hq⟩ := hf p
  apply hz
  refine ⟨q.left (IsLocalRing.closedPoint k), ?_⟩
  rw [← hp, ← hq]
  rfl

omit [IsAlgClosed k] in
/-- At generic points of components, the stalk map is an extension of fields. -/
private lemma at_generic_isSmooth [CharZero k] {X Z : OverField k}
    [IsReduced X.left] [IsReduced Z.left] {f : X.left ⟶ Z.left} [LocallyOfFiniteType f]
    [LocallyOfFinitePresentation f] (x : X.left) (hx : x ∈ genericPoints X.left)
    (hy : f x ∈ genericPoints Z.left) : x ∈ f.smoothLocus := by
  have := LocallyOfFiniteType.stalkMap f x
  let R := Z.left.presheaf.stalk (f x)
  let S := X.left.presheaf.stalk x
  let : Field R := (isField_stalk_of_closure_mem_irreducibleComponents _ _ hy).toField
  let : Field S := (isField_stalk_of_closure_mem_irreducibleComponents _ _ hx).toField
  let K := CommRingCat.of k
  let ψ : K ⟶ R := (Scheme.ΓSpecIso K).inv ≫
    (Spec K).presheaf.germ ⊤ (Z.hom (f x)) (by trivial) ≫ Z.hom.stalkMap (f x)
  let : CharZero R := charZero_of_injective_ringHom ψ.hom.injective
  rw [Scheme.Hom.mem_smoothLocus]
  algebraize [(f.stalkMap x).hom]
  exact Algebra.FormallySmooth.of_perfectField

private lemma generic_pair {X Z : Scheme} (f : X ⟶ Z) [Nonempty Z] [Surjective f] :
    ∃ x : X, x ∈ genericPoints X ∧ f x ∈ genericPoints Z := by
  let z : Z := Classical.choice inferInstance
  let Cz : irreducibleComponents Z := ⟨_, irreducibleComponent_mem_irreducibleComponents z⟩
  let y := genericPoints.ofComponent Cz
  obtain ⟨w, hw⟩ := f.surjective y.val
  let Cw : irreducibleComponents X := ⟨_, irreducibleComponent_mem_irreducibleComponents w⟩
  let x := genericPoints.ofComponent Cw
  have hsp : x.val ⤳ w := (genericPoints.isGenericPoint_ofComponent Cw).specializes
    mem_irreducibleComponent
  have hy : f x.val ⤳ y.val := hw ▸ hsp.map f.continuous
  have hle : closure {y.val} ⊆ closure {f x.val} := closure_minimal
    (by simpa only [Set.singleton_subset_iff] using specializes_iff_mem_closure.mp hy) isClosed_closure
  have h := y.property.2 (isIrreducible_singleton.closure) hle
  refine ⟨x, x.property, ?_⟩
  change closure {f x.val} ∈ irreducibleComponents Z
  rw [Set.Subset.antisymm h hle]
  exact y.property

end Geometry

section Action

variable {k : Type v} [Field k]
variable {G : OverField k} [GrpObj G]
variable {X Y : OverField k} [ModObj G X] [ModObj G Y]

private noncomputable def translateHom (g : Points G) (X : OverField k) [ModObj G X] : X ⟶ X :=
  (toUnit X ≫ g) • 𝟙 X

@[simp] private lemma comp_translate {T : OverField k} (t : T ⟶ X) (g : Points G) :
    t ≫ translateHom g X = (toUnit T ≫ g) • t := by
  rw [translateHom, ModObj.comp_smul]
  simp

private noncomputable def translate (g : Points G) (X : OverField k) [ModObj G X] : X ≅ X where
  hom := translateHom g X
  inv := translateHom g⁻¹ X
  hom_inv_id := by
    rw [comp_translate, translateHom, ← mul_smul, ← MonObj.comp_mul, inv_mul_cancel]
    rw [MonObj.comp_one, one_smul]
  inv_hom_id := by
    rw [comp_translate, translateHom, ← mul_smul, ← MonObj.comp_mul, mul_inv_cancel]
    rw [MonObj.comp_one, one_smul]

private noncomputable def orbit (x : Points X) : G ⟶ X := (𝟙 G) • (toUnit G ≫ x)

@[simp] private lemma comp_orbit {T : OverField k} (t : T ⟶ G) (x : Points X) :
    t ≫ orbit x = t • (toUnit T ≫ x) := by
  rw [orbit, ModObj.comp_smul]
  simp

@[simp] private lemma point_comp_orbit (p : Points G) (x : Points X) :
    p ≫ orbit x = p • x := by simp

private lemma orbit_equivariant (x : Points X) :
    let : ModObj G G := ModObj.regular G
    IsModHom G (orbit (G := G) x) := by
  let : ModObj G G := ModObj.regular G
  constructor
  change μ[G] ≫ orbit x = (G ◁ orbit x) ≫ γ[G,X]
  calc
    _ = (fst G G * snd G G) • (toUnit (G ⊗ G) ≫ x) := by
      rw [comp_orbit, Hom.mul_def, lift_fst_snd, Category.id_comp]
    _ = fst G G • (snd G G ≫ orbit x) := by rw [mul_smul, comp_orbit]
    _ = _ := by rw [Hom.smul_def, ← lift_whiskerLeft, lift_fst_snd, Category.id_comp]

private lemma orbit_translate (g : Points G) (x : Points X) :
    (let : ModObj G G := ModObj.regular G
     (translate g G).hom ≫ orbit x) = orbit x ≫ (translate g X).hom := by
  let : ModObj G G := ModObj.regular G
  let := orbit_equivariant (G := G) x
  exact IsModHom.map_smul (orbit (G := G) x) (toUnit G ≫ g) (𝟙 G) |>.trans (by
    change (toUnit G ≫ g) • (𝟙 G ≫ orbit x) = orbit x ≫ translateHom g X
    simp)

end Action

section SmoothOrbit

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
variable {G : OverField k} [GrpObj G]
variable {X : OverField k} [ModObj G X]

private lemma post_iso_smoothLocus {A B C : Scheme} (f : A ⟶ B) (e : B ⟶ C)
    [IsIso e] [LocallyOfFinitePresentation f] : (f ≫ e).smoothLocus = f.smoothLocus := by
  ext x
  change x ∈ (f ≫ e).smoothLocus ↔ x ∈ f.smoothLocus
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _

/-- Left translations move a smooth closed point of the orbit map to every closed point. -/
private lemma orbit_smooth (x : Points X)
    [IsReduced G.left] [LocallyOfFiniteType G.hom]
    [IsReduced X.left] [LocallyOfFiniteType X.hom]
    [Surjective (orbit (G := G) x).left] :
    Smooth (orbit (G := G) x).left := by
  let p : G ⟶ X := orbit x
  have : Surjective p.left := inferInstanceAs (Surjective (orbit (G := G) x).left)
  let := finiteType_over p
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Nonempty X.left := ⟨x.left (IsLocalRing.closedPoint k)⟩
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  have : LocallyOfFinitePresentation p.left := inferInstance
  obtain ⟨a, ha, hpa⟩ := generic_pair p.left
  have has : a ∈ p.left.smoothLocus := at_generic_isSmooth a ha hpa
  obtain ⟨b, hb, hbc⟩ := nonempty_inter_closedPoints ⟨a, has⟩
    p.left.smoothLocus.2.isLocallyClosed
  obtain ⟨g, hg⟩ := pointOn G b hbc
  apply (p.left.smoothLocus_eq_top_iff).mp
  apply top_le_iff.mp
  intro c _
  by_contra hc
  obtain ⟨d, hd, hdc⟩ := nonempty_inter_closedPoints ⟨c, hc⟩
    p.left.smoothLocus.2.isClosed_compl.isLocallyClosed
  obtain ⟨h, hh⟩ := pointOn G d hdc
  let : ModObj G G := ModObj.regular G
  let r := g * h⁻¹
  let eG : G.left ≅ G.left := (Over.forget _).mapIso (translate r G)
  let eX : X.left ≅ X.left := (Over.forget _).mapIso (translate r X)
  have he : eG.hom ≫ p.left = p.left ≫ eX.hom :=
    congrArg (fun a : G ⟶ X ↦ a.left) (orbit_translate r x)
  have hpt : h ≫ (translate r G).hom = g := by
    change h ≫ translateHom r G = g
    rw [comp_translate]
    rw [show toUnit (𝟙_ (OverField k)) = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp]
    change r * h = g
    simp [r, _root_.mul_assoc]
  have himg : eG.hom d = b := by
    rw [← hh, ← hg, ← hpt]
    rfl
  apply hd
  have hh' : d ∈ eG.hom ⁻¹ᵁ p.left.smoothLocus := by
    change eG.hom d ∈ p.left.smoothLocus
    rwa [himg]
  rw [Scheme.Hom.preimage_smoothLocus_eq] at hh'
  have hL : (eG.hom ≫ p.left).smoothLocus = (p.left ≫ eX.hom).smoothLocus := by
    ext t
    change t ∈ (eG.hom ≫ p.left).smoothLocus ↔ t ∈ (p.left ≫ eX.hom).smoothLocus
    simp only [Scheme.Hom.mem_smoothLocus, he]
  rwa [hL, post_iso_smoothLocus] at hh'

end SmoothOrbit

section Reduced
open scoped TensorProduct

/-- A flat étale algebra embeds in its reduced generic fiber. -/
private lemma reduced_of_etale_over_domain {R A : Type v} [CommRing R] [IsDomain R]
    [CommRing A] (f : R →+* A) (hf : f.Etale) : _root_.IsReduced A := by
  algebraize [f]
  have : Algebra.Etale R A := hf
  have := Algebra.FormallyUnramified.isReduced_of_field (FractionRing R) (FractionRing R ⊗[R] A)
  exact isReduced_of_injective Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R (FractionRing R)))

private lemma smooth_over_field_reduced {K : Type v} [Field K]
    {X : Scheme.{v}} (f : X ⟶ Spec (.of K)) [Smooth f] : IsReduced X := by
  choose U hU V hV hxV hle hstd using Smooth.exists_isStandardSmooth f
  let C := Scheme.AffineOpenCover.ofIsOpenCover V
    (IsOpenCover.mk (top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩)) hV
  refine @IsReduced.of_openCover X C.openCover ?_
  intro x
  obtain ⟨n, φ, _, hφ⟩ := (hstd x).exists_etale_mvPolynomial
  have he : U x = ⊤ := top_le_iff.mp fun z _ ↦
    (Subsingleton.elim z (f x)).symm ▸ hle x (hxV x)
  have hd : IsDomain Γ(Spec (.of K), U x) := by rw [he]; infer_instance
  exact (affine_isReduced_iff _).mpr (reduced_of_etale_over_domain φ hφ)

private lemma geomReduced_of_smooth {X Y : Scheme.{v}} (f : X ⟶ Y) [Smooth f] :
    GeometricallyReduced f := by
  constructor
  intro K _ y P a b h
  have : Smooth b := MorphismProperty.of_isPullback h (inferInstance : Smooth f)
  exact smooth_over_field_reduced b

end Reduced

section Quotients

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
variable {G H : OverField k} [GrpObj G]

omit [IsAlgClosed k] [CharZero k] in
private lemma epi_whiskerLeft {A B C : OverField k} (f : B ⟶ C)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left] : Epi (A ◁ f) := by
  let e := pullbackLeftPullbackSndIso A.hom C.hom f.left ≪≫
    pullback.congrHom (f₁ := A.hom) rfl f.w
  have hc : e.inv ≫ pullback.fst _ _ = (A ◁ f).left := by
    apply pullback.hom_ext
    · simp [e, pullback.map]
      exact pullback.lift_fst _ _ _
    · simp [e, pullback.map]
      exact pullback.lift_snd_assoc _ _ _ _
  have : Epi (A ◁ f).left := hc ▸ inferInstance
  exact Over.epi_of_epi_left _

/-- Descend the orbit map to any pointed variety whose stabilizer contains the subgroup. -/
private lemma quotient_of_transitive (i : H ⟶ G) (Y : Mod (OverField k) G)
    (y : Points Y.X) (hG : IsVariety G) (hY : IsVariety Y.X)
    (ht : ∀ z : Points Y.X, ∃ g : Points G, g • y = z)
    (hs : ∀ g : Points G, g • y = y ↔ ∃ h : Points H, h ≫ i = g) :
    IsQuotient i Y y := by
  have := hG.reduced
  have := hG.locallyOfFiniteType
  have := hG.quasiCompact
  have := hY.reduced
  have := hY.locallyOfFiniteType
  have := hY.quasiCompact
  let p : G ⟶ Y.X := orbit y
  have : Surjective (orbit (G := G) y).left :=
    surjective_of_points (orbit y) (by simpa [Function.Surjective] using ht)
  have : Surjective p.left := this
  have : Smooth p.left := orbit_smooth y
  have : QuasiCompact p.left := quasiCompact_over p
  have : Epi p := Over.epi_of_epi_left p
  refine ⟨hs, fun Z z hZ hfix ↦ ?_⟩
  have := hZ.separated
  have := hZ.locallyOfFiniteType
  let q : G ⟶ Z.X := orbit z
  let P := pullback p.left p.left
  let R : OverField k := Over.mk (pullback.fst p.left p.left ≫ G.hom)
  let a : R ⟶ G := Over.homMk (pullback.fst p.left p.left) rfl
  let b : R ⟶ G := Over.homMk (pullback.snd p.left p.left) (by
    change pullback.snd p.left p.left ≫ G.hom = pullback.fst p.left p.left ≫ G.hom
    calc
      _ = (pullback.snd p.left p.left ≫ p.left) ≫ Y.X.hom := by rw [Category.assoc, p.w]
      _ = (pullback.fst p.left p.left ≫ p.left) ≫ Y.X.hom := by rw [pullback.condition]
      _ = _ := by rw [Category.assoc, p.w])
  have hab : a ≫ p = b ≫ p := Over.OverMorphism.ext (pullback.condition (f := p.left) (g := p.left))
  have : GeometricallyReduced p.left := geomReduced_of_smooth p.left
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : IsReduced R.left := inferInstanceAs (IsReduced P)
  have : LocallyOfFiniteType R.hom := inferInstanceAs (LocallyOfFiniteType
    (pullback.fst p.left p.left ≫ G.hom))
  -- Test equality on rational points of the reduced fiber product.
  have heq : a ≫ q = b ≫ q := by
    apply morphism_ext_points
    intro t
    let g := t ≫ a
    let g' := t ≫ b
    have hy : g • y = g' • y := by
      simpa only [← Category.assoc, p, point_comp_orbit] using
        congrArg (fun m : R ⟶ Y.X ↦ t ≫ m) hab
    have hh : (g'⁻¹ * g) • y = y := by rw [mul_smul, hy, inv_smul_smul]
    obtain ⟨h, eh⟩ := (hs _).mp hh
    have hz : (g'⁻¹ * g) • z = z := eh ▸ hfix h
    have hgz : g • z = g' • z := by
      simpa only [smul_smul, mul_inv_cancel_left] using congrArg (fun s ↦ g' • s) hz
    simpa only [← Category.assoc, q, point_comp_orbit] using hgz
  have hpair : pullback.fst p.left p.left ≫ q.left = pullback.snd p.left p.left ≫ q.left :=
    congrArg (fun m : R ⟶ Z.X ↦ m.left) heq
  let d := EffectiveEpi.desc p.left q.left (fun g₁ g₂ e ↦ by
    let l : _ ⟶ P := pullback.lift g₁ g₂ e
    have hl₁ : l ≫ pullback.fst p.left p.left = g₁ := pullback.lift_fst _ _ _
    have hl₂ : l ≫ pullback.snd p.left p.left = g₂ := pullback.lift_snd _ _ _
    rw [← hl₁, ← hl₂, Category.assoc, Category.assoc, hpair])
  have hd : p.left ≫ d = q.left := EffectiveEpi.fac _ _ _
  let f : Y.X ⟶ Z.X := Over.homMk d (by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc, hd, q.w, p.w])
  have hf : p ≫ f = q := Over.OverMorphism.ext hd
  let : ModObj G G := ModObj.regular G
  have : IsModHom G p := orbit_equivariant (G := G) y
  have : IsModHom G q := orbit_equivariant (G := G) z
  have hep : Epi (G ◁ p) := epi_whiskerLeft p
  have hmod : IsModHom G f := by
    constructor
    change γ[G,Y.X] ≫ f = (G ◁ f) ≫ γ[G,Z.X]
    apply (cancel_epi (G ◁ p)).mp
    have ep : μ[G] ≫ p = (G ◁ p) ≫ γ[G,Y.X] := IsModHom.smul_hom (A := G) (f := p)
    have eq : μ[G] ≫ q = (G ◁ q) ≫ γ[G,Z.X] := IsModHom.smul_hom (A := G) (f := q)
    calc
      _ = (μ[G] ≫ p) ≫ f := by rw [ep, Category.assoc]
      _ = μ[G] ≫ q := by rw [Category.assoc, hf]
      _ = (G ◁ q) ≫ γ[G,Z.X] := eq
      _ = _ := by rw [← hf, whiskerLeft_comp, Category.assoc]
  let F : Y ⟶ Z := Mod.Hom.mk' (M := Y) (N := Z) f hmod.smul_hom
  have hp₁ : (1 : Points G) ≫ p = y := by simp [p]
  have hq₁ : (1 : Points G) ≫ q = z := by simp [q]
  refine ⟨F, ?_, ?_⟩
  · show y ≫ f = z
    rw [← hp₁, Category.assoc, hf, hq₁]
  · intro m hm
    apply Mod.hom_ext
    apply (cancel_epi p).mp
    change p ≫ m.hom = p ≫ f
    rw [hf]
    exact (IsModHom.map_smul m.hom (𝟙 G) (toUnit G ≫ y)).trans (by
      simp [Category.assoc, hm, q, orbit])

end Quotients


end OMA.S_mo_278079

open OMA.S_mo_278079

theorem OMA.solution : type_of% @OMA.S_mo_278079.main := by
  intro k _ _ _ G H _ _ i _ hG _ _ _ _ Y X y₀ x₀ hY hX ht hs hXQ
  have hYQ := OMA.S_mo_278079.quotient_of_transitive i Y y₀ hG hY ht hs
  have hfixY : Stabilizes i (X := Y) y₀ := fun h ↦ (hs _).mpr ⟨h, rfl⟩
  have hfixX : Stabilizes i (X := X) x₀ := fun h ↦ (hXQ.1 _).mpr ⟨h, rfl⟩
  obtain ⟨f, hf, hfu⟩ := hYQ.2 X x₀ hX hfixX
  obtain ⟨g, hg, hgu⟩ := hXQ.2 Y y₀ hY hfixY
  have hfg : f ≫ g = 𝟙 Y := by
    have hc : y₀ ≫ (f ≫ g).hom = y₀ := by
      rw [Mod.comp_hom', ← Category.assoc, hf, hg]
    exact (hYQ.2 Y y₀ hY hfixY).unique hc (by simp)
  have hgf : g ≫ f = 𝟙 X := by
    have hc : x₀ ≫ (g ≫ f).hom = x₀ := by
      rw [Mod.comp_hom', ← Category.assoc, hg, hf]
    exact (hXQ.2 X x₀ hX hfixX).unique hc (by simp)
  let e : Y ≅ X := ⟨f, g, hfg, hgf⟩
  refine ⟨⟨e, hf, fun e' he' ↦ Iso.ext (hfu e'.hom he')⟩, ?_⟩
  intro ν hν
  rw [hgu ν hν]
  let e' : X.X ≅ Y.X := (Mod.forget (D := OverField k) G).mapIso e.symm
  change IsIso e'.hom
  infer_instance
