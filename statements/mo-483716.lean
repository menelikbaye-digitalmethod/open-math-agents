import Mathlib

/-!
# Are maps between cohomology of homogeneous vector bundles morphisms of representations?

Source: https://mathoverflow.net/questions/483716 (AleK3, 6 December 2024)
Credit: @sobrien032

"My question is whether the maps between cohomology groups are morphisms of representations."

`main` states the affirmative answer, including the initial zero arrow and the connecting
homomorphisms in every degree.

Conventions:
* We use the complex algebraic reading of rational homogeneous variety. `ComplexScheme` is
  the category of schemes over `Spec ℂ`, and `Point` means a complex point. `ComplexGroup`
  is a group object there. `AlgebraicAction` gives a left action with its laws on all
  scheme-valued points. `translate` acts on such points, and `translation` is the automorphism
  of the variety given by a complex point of the group.
* `RationalHomogeneousSpace` encodes a connected reductive complex algebraic group `G`, a
  closed subgroup `P`, and its proper homogeneous quotient `X = G/P`. From the chosen point
  of `X`, the orbit map `q : G → X` is smooth and surjective. The pullback condition identifies
  `G × P` with `G ×_X G` via `(g,p) ↦ (g,gp)`, so `q` is the quotient torsor and properness
  is the parabolic condition. The action on the quotient is induced by left multiplication.
  Reductivity means that every smooth connected closed normal unipotent subgroup is trivial.
  Unipotence is expressed by an algebraic closed matrix embedding whose elements differ from
  the identity by nilpotent matrices. The entries of the matrix and its inverse generate the
  coordinate algebra, and `evalPoint` evaluates those entries at a complex point.
* A homogeneous vector bundle is a finite locally free sheaf of `𝒪_X`-modules with an
  algebraic `Linearization`. The isomorphism goes from the pullback along the projection
  `G × X → X` to the pullback along the action. Its identity and cocycle laws are checked
  on all scheme-valued points via `linearizationAt`. `Equivariant` is the commutative
  square for a map between these linearizations. The short exact sequence is in `X.Modules`.
* `Cohomology E n` is sheaf cohomology, realized as `Ext^n(𝒪_X,E)` in `X.Modules`.
  Hom from the structure module is global sections. The two maps in degree `n` compose
  with the corresponding degree-zero Ext classes, and the connecting map composes with
  the degree-one extension class of the short exact sequence. These are the maps in
  Mathlib's covariant Ext long exact sequence, including from degree zero to degree one.
* The action of a complex point `g` comes from exact pullback along translation by
  `g⁻¹`, the canonical identification of the pulled-back structure module, and
  the inverse of the restricted bundle linearization. In degree zero this sends a
  section `s` to `x ↦ g · s(g⁻¹ · x)`. The conclusion writes equivariance of the
  cohomology maps as commutation with this operator for every point `g` and every
  cohomology class. The arrows are linear for the usual scalar action, since
  postcomposition commutes with precomposition by scalar multiplication on `𝒪_X`.
  Commutation with the action on complex points is the intertwining condition
  for the canonical representations. The finite dimensionality in the question
  comes from properness of `X` and coherence of the bundles.
* The final paragraph of the source proposes a proof via a comparison of derived functors.
  It is motivation for the question about the long exact sequence.
-/

namespace OMA.S_mo_483716

open CategoryTheory CategoryTheory.Abelian CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules hiding pullback
open scoped CategoryTheory.MonObj

noncomputable abbrev ComplexScheme := Over (Scheme.Spec.obj (Opposite.op (CommRingCat.of ℂ)))

abbrev ComplexGroup := CategoryTheory.Grp ComplexScheme

abbrev Point (Y : ComplexScheme) := (𝟙_ ComplexScheme) ⟶ Y

structure AlgebraicAction (G : ComplexGroup) (X : ComplexScheme) where
  act : G.X ⊗ X ⟶ X
  unit : ∀ {T : ComplexScheme} (x : T ⟶ X), lift (1 : T ⟶ G.X) x ≫ act = x
  mul : ∀ {T : ComplexScheme} (g h : T ⟶ G.X) (x : T ⟶ X),
    lift (g * h) x ≫ act = lift g (lift h x ≫ act) ≫ act

noncomputable abbrev AlgebraicAction.translate {G : ComplexGroup} {X : ComplexScheme}
    (a : AlgebraicAction G X) {T : ComplexScheme} (g : T ⟶ G.X) (x : T ⟶ X) : T ⟶ X :=
  lift g x ≫ a.act

noncomputable def AlgebraicAction.translation {G : ComplexGroup} {X : ComplexScheme}
    (a : AlgebraicAction G X) (g : Point G.X) : X ≅ X where
  hom := a.translate (toUnit X ≫ g) (𝟙 X)
  inv := a.translate (toUnit X ≫ g⁻¹) (𝟙 X)
  hom_inv_id := by
    simp only [AlgebraicAction.translate, ← Category.assoc, comp_lift, comp_toUnit, Category.comp_id]
    rw [← a.mul]
    simpa only [← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one] using a.unit (𝟙 X)
  inv_hom_id := by
    simp only [AlgebraicAction.translate, ← Category.assoc, comp_lift, comp_toUnit, Category.comp_id]
    rw [← a.mul]
    simpa only [← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one] using a.unit (𝟙 X)

noncomputable abbrev CoordinateRing (Y : ComplexScheme) :=
  ((algΓ (CommRingCat.of ℂ)).obj Y).unop

noncomputable def evalPoint {Y : ComplexScheme} (y : Point Y) : CoordinateRing Y →+* ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp y.left.appTop.hom

noncomputable def IsUnipotent (N : ComplexGroup) : Prop :=
  ∃ (d : ℕ) (A : Matrix.GeneralLinearGroup (Fin d) (CoordinateRing N.X)),
    let ρ := fun h : Point N.X => Matrix.GeneralLinearGroup.map (evalPoint h) A
    (∀ h k, ρ (h * k) = ρ h * ρ k) ∧
    Algebra.adjoin ℂ
      (Set.range (fun ij : Fin d × Fin d => A.val ij.1 ij.2) ∪
        Set.range (fun ij : Fin d × Fin d => (A⁻¹).val ij.1 ij.2)) = ⊤ ∧
    ∀ h, IsNilpotent ((ρ h).val - 1)

noncomputable def IsReductive (G : ComplexGroup) : Prop :=
  ∀ (N : ComplexGroup) (i : N ⟶ G),
    Smooth N.X.hom → ConnectedSpace N.X.left → IsClosedImmersion i.hom.hom.left →
    (∀ (T : ComplexScheme) (g : T ⟶ G.X) (h : T ⟶ N.X),
      ∃ k : T ⟶ N.X, g * (h ≫ i.hom.hom) * g⁻¹ = k ≫ i.hom.hom) →
    IsUnipotent N → ∀ h : Point N.X, h = 1

noncomputable def AlgebraicAction.orbitMap {G : ComplexGroup} {X : ComplexScheme}
    (a : AlgebraicAction G X) (x : Point X) : G.X ⟶ X :=
  a.translate (𝟙 G.X) (toUnit G.X ≫ x)

noncomputable def rightMultiplication {P G : ComplexGroup} (i : P ⟶ G) :
    G.X ⊗ P.X ⟶ G.X := fst G.X P.X * (snd G.X P.X ≫ i.hom.hom)

structure RationalHomogeneousSpace where
  G : ComplexGroup
  P : ComplexGroup
  X : ComplexScheme
  action : AlgebraicAction G X
  point : Point X
  inclusion : P ⟶ G
  groupAffine : IsAffine G.X.left
  groupSmooth : Smooth G.X.hom
  groupConnected : ConnectedSpace G.X.left
  groupReductive : IsReductive G
  closedSubgroup : IsClosedImmersion inclusion.hom.hom.left
  properQuotient : IsProper X.hom
  smoothOrbitMap : Smooth (action.orbitMap point).left
  surjectiveOrbitMap : Surjective (action.orbitMap point).left
  quotientTorsor : IsPullback (fst G.X P.X).left (rightMultiplication inclusion).left
    (action.orbitMap point).left (action.orbitMap point).left

noncomputable abbrev preimage {X Y : ComplexScheme} (f : X ⟶ Y) :
    Y.left.Modules ⥤ X.left.Modules := Scheme.Modules.pullback f.left

noncomputable def preimageCongr {X Y : ComplexScheme} {f g : X ⟶ Y} (h : f = g) :
    preimage f ≅ preimage g := pullbackCongr (congrArg (·.left) h)

noncomputable def linearizationAt {G : ComplexGroup} {X : ComplexScheme}
    {a : AlgebraicAction G X} {E : X.left.Modules}
    (linE : (preimage (snd G.X X)).obj E ≅ (preimage a.act).obj E)
    {T : ComplexScheme} (g : T ⟶ G.X) (x : T ⟶ X) :
    (preimage x).obj E ≅ (preimage (a.translate g x)).obj E :=
  (preimageCongr (lift_snd g x).symm).app E ≪≫
    (pullbackComp (lift g x).left (snd G.X X).left).symm.app E ≪≫
    (preimage (lift g x)).mapIso linE ≪≫ (pullbackComp (lift g x).left a.act.left).app E

structure Linearization {G : ComplexGroup} {X : ComplexScheme}
    (a : AlgebraicAction G X) (E : X.left.Modules) where
  iso : (preimage (snd G.X X)).obj E ≅ (preimage a.act).obj E
  unit : ∀ {T : ComplexScheme} (x : T ⟶ X),
    (linearizationAt iso (1 : T ⟶ G.X) x).hom ≫ (preimageCongr (a.unit x)).hom.app E = 𝟙 _
  cocycle : ∀ {T : ComplexScheme} (g h : T ⟶ G.X) (x : T ⟶ X),
    (linearizationAt iso (g * h) x).hom ≫ (preimageCongr (a.mul g h x)).hom.app E =
      (linearizationAt iso h x).hom ≫ (linearizationAt iso g (a.translate h x)).hom

noncomputable def FiniteLocallyFree {X : ComplexScheme} (E : X.left.Modules) : Prop :=
  let M : SheafOfModules X.left.ringCatSheaf := E
  ∃ D : SheafOfModules.LocalGeneratorsData.{0} M, D.IsLocallyFreeData ∧ D.IsFiniteType

noncomputable def Equivariant {G : ComplexGroup} {X : ComplexScheme}
    {a : AlgebraicAction G X} {E F : X.left.Modules}
    (linE : Linearization a E) (linF : Linearization a F) (f : E ⟶ F) : Prop :=
  ∀ (T : ComplexScheme) (g : T ⟶ G.X) (x : T ⟶ X),
    (linearizationAt linE.iso g x).hom ≫ (preimage (a.translate g x)).map f =
      (preimage x).map f ≫ (linearizationAt linF.iso g x).hom

noncomputable def translationOfScheme {G : ComplexGroup} {X : ComplexScheme}
    (a : AlgebraicAction G X) (g : Point G.X) : X.left ≅ X.left :=
  (Over.forget _).mapIso (a.translation g)

noncomputable def Linearization.atPoint {G : ComplexGroup} {X : ComplexScheme}
    {a : AlgebraicAction G X} {E : X.left.Modules} (linE : Linearization a E) (g : Point G.X) :
    E ≅ (Scheme.Modules.pullback (translationOfScheme a g).hom).obj E :=
  (pullbackId X.left).symm.app E ≪≫ linearizationAt linE.iso (toUnit X ≫ g) (𝟙 X)

noncomputable abbrev modulePullbackEquivalence {X Y : Scheme} (e : X ≅ Y) :
    (Scheme.Modules.pullback e.hom).IsEquivalence :=
  Functor.IsEquivalence.mk' (Scheme.Modules.pullback e.inv)
    ((pullbackId Y).symm ≪≫ (pullbackCongr e.inv_hom_id).symm ≪≫
      (pullbackComp e.inv e.hom).symm)
    (pullbackComp e.hom e.inv ≪≫ pullbackCongr e.hom_inv_id ≪≫ pullbackId X)

noncomputable abbrev structureModule (X : Scheme) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

noncomputable def pullbackStructureModule {X Y : Scheme} (e : X ≅ Y) :
    structureModule X ⟶ (Scheme.Modules.pullback e.hom).obj (structureModule Y) := by
  let b := Scheme.forgetToTop.mapIso e
  letI : (SheafOfModules.pushforward e.hom.toRingCatSheafHom : X.Modules ⥤ Y.Modules).IsRightAdjoint :=
    (inferInstance : (pushforward e.hom).IsRightAdjoint)
  letI : (TopologicalSpace.Opens.map e.hom.base).IsEquivalence := by
    change (TopologicalSpace.Opens.map b.hom).IsEquivalence
    apply Functor.IsEquivalence.mk' (TopologicalSpace.Opens.map b.inv)
    · exact (TopologicalSpace.Opens.mapId _).symm ≪≫
        TopologicalSpace.Opens.mapIso _ _ b.inv_hom_id.symm ≪≫ TopologicalSpace.Opens.mapComp _ _
    · exact (TopologicalSpace.Opens.mapComp _ _).symm ≪≫
        TopologicalSpace.Opens.mapIso _ _ b.hom_inv_id ≪≫ TopologicalSpace.Opens.mapId _
  letI : (TopologicalSpace.Opens.map e.hom.base).Final := inferInstance
  let u := SheafOfModules.pullbackObjUnitToUnit
    (F := TopologicalSpace.Opens.map e.hom.base) e.hom.toRingCatSheafHom
  let hu : IsIso u := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
    (F := TopologicalSpace.Opens.map e.hom.base) e.hom.toRingCatSheafHom
  exact @CategoryTheory.inv _ _ _ _ u hu

section

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

noncomputable def cohomAction {A M : C} (F : C ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (source : A ⟶ F.obj A) (coeff : F.obj M ⟶ M) {n : ℕ} (x : Ext A M n) : Ext A M n :=
  ((Ext.mk₀ source).comp (x.mapExactFunctor F) (zero_add n)).comp (Ext.mk₀ coeff) (add_zero n)

end

noncomputable abbrev Cohomology {X : Scheme.{0}} (E : X.Modules) (n : ℕ) : Type 1 :=
  letI := HasExt.standard X.Modules
  Ext (structureModule X) E n

noncomputable def cohomologyMap {X : Scheme.{0}} {E F : X.Modules}
    (f : E ⟶ F) (n : ℕ) : Cohomology E n →+ Cohomology F n :=
  letI := HasExt.standard X.Modules
  (Ext.mk₀ f).postcomp (structureModule X) (add_zero n)

noncomputable def connectingMap {X : Scheme.{0}} {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (n : ℕ) : Cohomology S.X₃ n →+ Cohomology S.X₁ (n + 1) :=
  letI := HasExt.standard X.Modules
  hS.extClass.postcomp (structureModule X) (show n + 1 = n + 1 from rfl)

noncomputable def cohomologyTranslate {G : ComplexGroup} {X : ComplexScheme}
    {a : AlgebraicAction G X} {E : X.left.Modules} (lin : Linearization a E)
    (g : Point G.X) (n : ℕ) (x : Cohomology E n) : Cohomology E n :=
  letI := HasExt.standard X.left.Modules
  let t := translationOfScheme a g⁻¹
  letI := modulePullbackEquivalence t
  cohomAction (Scheme.Modules.pullback t.hom) (pullbackStructureModule t) (lin.atPoint g⁻¹).inv x

theorem main :
    ∀ (Z : RationalHomogeneousSpace) (S : ShortComplex Z.X.left.Modules) (hS : S.ShortExact),
    FiniteLocallyFree S.X₁ → FiniteLocallyFree S.X₂ → FiniteLocallyFree S.X₃ →
    ∀ (lin₁ : Linearization Z.action S.X₁) (lin₂ : Linearization Z.action S.X₂)
      (lin₃ : Linearization Z.action S.X₃),
    Equivariant lin₁ lin₂ S.f → Equivariant lin₂ lin₃ S.g →
    ∀ g : Point Z.G.X,
      cohomologyTranslate lin₁ g 0 0 = 0 ∧ ∀ n : ℕ,
      (∀ x : Cohomology S.X₁ n,
        cohomologyMap S.f n (cohomologyTranslate lin₁ g n x) =
          cohomologyTranslate lin₂ g n (cohomologyMap S.f n x)) ∧
      (∀ x : Cohomology S.X₂ n,
        cohomologyMap S.g n (cohomologyTranslate lin₂ g n x) =
          cohomologyTranslate lin₃ g n (cohomologyMap S.g n x)) ∧
      (∀ x : Cohomology S.X₃ n,
        connectingMap hS n (cohomologyTranslate lin₃ g n x) =
          cohomologyTranslate lin₁ g (n + 1) (connectingMap hS n x)) := by
  sorry

end OMA.S_mo_483716
