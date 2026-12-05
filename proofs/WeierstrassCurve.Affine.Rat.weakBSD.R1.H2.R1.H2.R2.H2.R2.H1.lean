import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2

/-!
# Restriction of locally trivial classes to the two-division field

Choose an isomorphism of the algebraic closures over the splitting field embedded
in the rational algebraic closure. Transporting points along it gives the coefficient
isomorphism. At each place above a rational place, the two composite embeddings of
the rational algebraic closure differ by a Galois automorphism. Conjugating the
local principal cocycle therefore gives a principal cocycle upstairs.

The degree-one cohomology lemmas, the comparison of embeddings, and the crossed
cocycle conjugation calculation below are adapted from the DegreeOne and ShaBridge
blocks by @carterleffen in the merged proof
`proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.lean`.
-/
section

/-
# Degree-one continuous cohomology in terms of inhomogeneous cocycles

Mathlib's `continuousCohomology 1 X` is the homology of the complex of homogeneous cochains
in `TopModuleCat`. This file unwinds it: every class is represented by a cycle `z`, and
`inhom X z : G → X`, `σ ↦ F(1)(σ)` is a continuous crossed homomorphism; the class of `z`
vanishes exactly when `inhom X z` is a principal crossed homomorphism `σ ↦ σ a - a`.
Restriction along a continuous group homomorphism is precomposition.
-/

open CategoryTheory Limits

namespace BSDResearch.ShaBridge

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (K.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

end

private noncomputable def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

open TopRep ContRepresentation ContinuousCohomology

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

/-- The inhomogeneous cocycle `σ ↦ F(1)(σ)` attached to a degree-one cycle. -/
noncomputable def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem continuous_inhom (z : cocycles X 1) : Continuous (inhom X z) :=
  (((homogeneousCochains X).iCycles 1 z).1 1).continuous

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact (sub_eq_zero.mp h2.symm)

/-- `inhom z` is a crossed homomorphism. -/
theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

/-- A cycle whose class vanishes has a principal inhomogeneous cocycle. -/
theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

/-- A cycle with principal inhomogeneous cocycle has vanishing class. The degree-zero cochain
`σ ↦ σ a` is continuous because it equals `inhom z + a`. -/
theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

variable (φ : H →ₜ* G)

theorem map_π (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

/-- Restriction is precomposition on inhomogeneous cocycles. -/
theorem inhom_cocyclesMap (z : cocycles X 1) (τ : H) :
    inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ =
      inhom X z (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  show ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
    (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]
  rfl

/-- If the restriction of the class of `z` along `φ` vanishes, then `inhom z ∘ φ` is principal. -/
theorem inhom_of_map_eq_zero (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [map_π] at h
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h
  exact ⟨a, fun τ ↦ (inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩

end Rep

end BSDResearch.ShaBridge

end
namespace BSDResearch.ShaBridge

noncomputable section

/- ### Two embeddings of a normal algebraic extension differ by an automorphism -/

theorem exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Normal K L] (f g : L →+* M) (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
    ∃ ρ : L ≃ₐ[K] L, ∀ x, g x = f (ρ x) := by
  let _ : Algebra K M := (f.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] M := { f with commutes' := fun _ ↦ rfl }
  let g' : L →ₐ[K] M := { g with commutes' := fun r ↦ hfg r }
  let e : L ≃ₐ[K] f'.fieldRange := AlgEquiv.ofInjectiveField f'
  have : Normal K f'.fieldRange := Normal.of_algEquiv e
  have hr : (g'.comp e.symm.toAlgHom).fieldRange = f'.fieldRange :=
    AlgHom.fieldRange_of_normal (E := f'.fieldRange) _
  have hmem (x : L) : g' x ∈ f'.range := by
    have h1 : g' x ∈ (g'.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
    rw [hr] at h1
    exact h1
  let ρ' : L →ₐ[K] L := e.symm.toAlgHom.comp
    ((g'.codRestrict f'.range hmem).comp (AlgHom.id K L))
  have hρ' (x : L) : f (ρ' x) = g x := by
    have h1 : e (ρ' x) = ⟨g' x, hmem x⟩ := e.apply_symm_apply ⟨g' x, hmem x⟩
    exact congrArg Subtype.val h1
  exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x ↦ (hρ' x).symm⟩

/- ### Conjugating a principal crossed homomorphism -/

theorem crossed_conj {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (t r s : G) (hrs : t * r = r * s) (Q : M) (hQ : c t = act t Q - Q) :
    c s = act s (act r⁻¹ (Q + c r)) - act r⁻¹ (Q + c r) := by
  have hs : s = r⁻¹ * (t * r) := by rw [hrs, inv_mul_cancel_left]
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hone] at this
    exact left_eq_add.mp this
  have hinv : c r⁻¹ = -act r⁻¹ (c r) := by
    have := hc r⁻¹ r
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : act s (act r⁻¹ (Q + c r)) = act r⁻¹ (act t (Q + c r)) := by
    rw [← hmul, ← hmul, hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, hs, hc, hc, hinv, hQ]
  simp only [map_add, map_sub]
  abel

/- ### The restriction map of absolute Galois groups -/

universe u

/-- `Field.absoluteGaloisGroup.map f` is restriction along some embedding of algebraic closures
extending `f`. -/
theorem absoluteGaloisGroup_map_spec {K V : Type u} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ : Algebra K V := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := g.toAlgebra
  refine ⟨g, fun r ↦ g.commutes r, fun τ x ↦ ?_⟩
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x


end
end BSDResearch.ShaBridge

open WeierstrassCurve CategoryTheory ContinuousCohomology TopRep
namespace ShaRestriction
noncomputable section
abbrev C (F : Type) [Field F] := AlgebraicClosure F
abbrev G (F : Type) [Field F] := Field.absoluteGaloisGroup F
variable {K : Type} [Field K] [NumberField K]
local instance rationalClosure : Algebra ℚ (C ℚ) := AlgebraicClosure.instAlgebra ℚ
variable [Algebra K (C ℚ)] [IsScalarTower ℚ K (C ℚ)]
def closureEquiv : C ℚ ≃ₐ[K] C K := by
  letI : IsAlgClosure K (C ℚ) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  exact IsAlgClosure.equiv K _ _

variable (e : C ℚ ≃ₐ[K] C K)
def groupRes : G K →ₜ* G ℚ := by
  letI : Algebra (C ℚ) (C K) := e.toAlgHom.toAlgebra
  letI : IsScalarTower ℚ (C ℚ) (C K) := .of_algebraMap_eq fun x ↦ by
    exact (e.toRingEquiv.toRingHom.toRatAlgHom.commutes x).symm
  exact Field.absoluteGaloisGroup.mapOfAlgebra ℚ K

theorem groupRes_spec (τ : G K) (x : C ℚ) : e ((groupRes e τ).toAlgHom x) = τ.toAlgHom (e x) := by
  letI : Algebra (C ℚ) (C K) := e.toAlgHom.toAlgebra
  letI : IsScalarTower ℚ (C ℚ) (C K) := .of_algebraMap_eq fun x ↦ by
    exact (e.toRingEquiv.toRingHom.toRatAlgHom.commutes x).symm
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars ℚ) (C ℚ) x

theorem liftFix (g : G ℚ) (hg : ∀ k : K, g.toAlgHom (algebraMap K (C ℚ) k) = algebraMap K (C ℚ) k) :
    ∃ τ : G K, groupRes e τ = g := by
  let g' : C ℚ ≃ₐ[K] C ℚ := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) hg
  let τ := (e.symm.trans g').trans e
  refine ⟨τ, AlgEquiv.ext fun x ↦ e.injective ((groupRes_spec e τ x).trans ?_)⟩
  change e (g.toAlgHom (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  rfl

-- With the composite rational algebra structure the two base changes agree on coefficients.
open scoped Classical
variable (E : Affine ℚ)

def pointRes : E.galoisRepresentation →+ (E.baseChange K).toAffine.galoisRepresentation := by
  letI : Algebra ℚ (C K) := ((algebraMap K (C K)).comp (algebraMap ℚ K)).toAlgebra
  exact Affine.Point.map (W' := E) e.toRingEquiv.toRingHom.toRatAlgHom

theorem pointRes_bijective : Function.Bijective (pointRes e E) := by
  letI : Algebra ℚ (C K) := ((algebraMap K (C K)).comp (algebraMap ℚ K)).toAlgebra
  let inv := Affine.Point.map (W' := E) e.symm.toRingEquiv.toRingHom.toRatAlgHom
  have h₁ (P : E.galoisRepresentation) : inv (pointRes e E P) = P := by
    cases P with
    | zero => rfl
    | some x y h => exact (Affine.Point.some.injEq ..).mpr ⟨e.symm_apply_apply x, e.symm_apply_apply y⟩
  have h₂ (P : (E.baseChange K).toAffine.galoisRepresentation) : pointRes e E (inv P) = P := by
    cases P with
    | zero => rfl
    | some x y h => exact (Affine.Point.some.injEq ..).mpr ⟨e.apply_symm_apply x, e.apply_symm_apply y⟩
  exact ⟨Function.LeftInverse.injective h₁, Function.RightInverse.surjective h₂⟩

theorem pointRes_action (τ : G K) (P : E.galoisRepresentation) :
    pointRes e E (E.galoisRepresentation.ρ (groupRes e τ) P) =
      (E.baseChange K).toAffine.galoisRepresentation.ρ τ (pointRes e E P) := by
  letI : Algebra ℚ (C K) := ((algebraMap K (C K)).comp (algebraMap ℚ K)).toAlgebra
  change Affine.Point.map _ (Affine.Point.map (groupRes e τ).toAlgHom P) =
    Affine.Point.map (W' := E.baseChange K) τ.toAlgHom (pointRes e E P)
  cases P with
  | zero => rfl
  | some x y h =>
    apply (Affine.Point.some.injEq ..).mpr
    exact ⟨groupRes_spec e τ x, groupRes_spec e τ y⟩

def coeff : res (groupRes e : G K →* G ℚ) E.galoisRepresentation ⟶
    (E.baseChange K).toAffine.galoisRepresentation :=
  by
    letI : TopologicalSpace (E.baseChange (C ℚ)).toAffine.Point := ⊥
    letI : TopologicalSpace (((E.baseChange K).baseChange (C K)).toAffine.Point) := ⊥
    letI : DiscreteTopology (E.baseChange (C ℚ)).toAffine.Point := ⟨rfl⟩
    letI : DiscreteTopology (res (groupRes e : G K →* G ℚ) E.galoisRepresentation) := ⟨rfl⟩
    exact ConcreteCategory.ofHom (C := TopRep ℤ (G K))
      { toContinuousLinearMap := { (pointRes e E).toIntLinearMap with cont := continuous_of_discreteTopology }
        isIntertwining' := fun τ ↦ ContinuousLinearMap.ext (pointRes_action e E τ) }

end
end ShaRestriction
open NumberField IsDedekindDomain
namespace ShaRestriction
variable {K : Type} [Field K] [NumberField K]
theorem infinitePlace (w : InfinitePlace K) :
    ∃ v : InfinitePlace ℚ, Nonempty (v.Completion →+* w.Completion) := by
  let v := w.comap (algebraMap ℚ K)
  letI : w.LiesOver v := ⟨rfl⟩
  exact ⟨v, ⟨NumberField.LiesOver.completionMap⟩⟩

theorem finitePlace (w : HeightOneSpectrum (𝓞 K)) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), Nonempty (v.adicCompletion ℚ →+* w.adicCompletion K) := by
  let v := w.under (𝓞 ℚ)
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let j := UniformSpace.Completion.mapRingHom _
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ K v w).continuous
  exact ⟨v, ⟨((HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp j).comp
    (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom⟩⟩
end ShaRestriction
open CategoryTheory ContinuousCohomology TopRep BSDResearch.ShaBridge
namespace ShaRestriction
noncomputable section
local instance rationalClosureLocal : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
variable {H J : Type} [Group H] [Group J] [TopologicalSpace H] [TopologicalSpace J]
  [IsTopologicalGroup H] [IsTopologicalGroup J] {X : TopRep ℤ J} {Y : TopRep ℤ H}

theorem inhom_map (φ : H →ₜ* J) (m : res (φ : H →* J) X ⟶ Y)
    (z : cocycles X 1) (s : H) :
    inhom Y (cocyclesMap φ m 1 z) s = m.hom (inhom X z (φ s)) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ m) 1) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  unfold inhom
  rw [h]
  change m.hom (((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ s)) = _
  rw [map_one]

-- Two embeddings of the rational algebraic closure give conjugate restrictions.
theorem conjugatePaths {V W K : Type} [Field V] [Field W] [Field K] (v : ℚ →+* V) (j : V →+* W) (i : K →+* W)
    (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (φ : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ)
    (hφ : ∀ τ x, e ((φ τ).toAlgHom x) = τ.toAlgHom (e x)) :
    ∃ r : Field.absoluteGaloisGroup ℚ, ∀ τ : Field.absoluteGaloisGroup W,
      Field.absoluteGaloisGroup.map v (Field.absoluteGaloisGroup.map j τ) * r =
      r * φ (Field.absoluteGaloisGroup.map i τ) := by
  obtain ⟨a, _, ha⟩ := absoluteGaloisGroup_map_spec v
  obtain ⟨b, _, hb⟩ := absoluteGaloisGroup_map_spec j
  obtain ⟨d, _, hd⟩ := absoluteGaloisGroup_map_spec i
  let f := b.comp a
  let g := d.comp e
  obtain ⟨r, hr⟩ := exists_algEquiv_of_ringHom (K := ℚ) f g (fun q ↦
    RingHom.congr_fun (Subsingleton.elim (g.comp (algebraMap ℚ _)) (f.comp (algebraMap ℚ _))) q)
  refine ⟨r, fun τ ↦ AlgEquiv.ext fun x ↦ f.injective ?_⟩
  change b (a ((Field.absoluteGaloisGroup.map v
    (Field.absoluteGaloisGroup.map j τ)).toAlgHom (r x))) = f (r ((φ (Field.absoluteGaloisGroup.map i τ)).toAlgHom x))
  rw [← hr]
  calc
    _ = τ.toAlgHom (f (r x)) := by
      exact (congrArg b (ha _ _)).trans (hb _ _)
    _ = τ.toAlgHom (g x) := congrArg τ.toAlgHom (hr x).symm
    _ = _ := ((congrArg d (hφ _ _)).trans (hd _ _)).symm

theorem localPrincipal {V W K : Type} [Field V] [Field W] [Field K]
    (v : ℚ →+* V) (j : V →+* W) (i : K →+* W)
    (e : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (φ : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ)
    (hφ : ∀ τ x, e ((φ τ).toAlgHom x) = τ.toAlgHom (e x))
    {A : TopRep ℤ (Field.absoluteGaloisGroup ℚ)} (z : cocycles A 1)
    (h : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map v) (𝟙 _) 1)
        (π A 1 z) = 0) :
    ∃ a : A, ∀ τ : Field.absoluteGaloisGroup W,
      let s := φ (Field.absoluteGaloisGroup.map i τ)
      inhom A z s = A.ρ s a - a := by
  obtain ⟨Q, hQ⟩ := inhom_of_map_eq_zero _ z h
  obtain ⟨r, hr⟩ := conjugatePaths v j i e φ hφ
  refine ⟨A.ρ r⁻¹ (Q + inhom A z r), fun τ ↦ ?_⟩
  letI : Module ℤ A := A.hV2
  exact crossed_conj (fun g ↦ (A.ρ g).toLinearMap.toAddMonoidHom)
    (fun a b m ↦ by change A.ρ (a*b) m = _; rw [map_mul]; rfl)
    (fun m ↦ by change A.ρ 1 m = m; rw [map_one]; rfl)
    (inhom A z) (inhom_mul z) _ r _ (hr τ) Q (hQ _)
end
end ShaRestriction

open CategoryTheory WeierstrassCurve TopRep ContinuousCohomology BSDResearch.ShaBridge
namespace ShaRestriction
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local instance rationalClosureResult : Algebra ℚ (C ℚ) := AlgebraicClosure.instAlgebra ℚ
variable [Algebra K (C ℚ)] [IsScalarTower ℚ K (C ℚ)]
variable (e : C ℚ ≃ₐ[K] C K) (E : Affine ℚ)

abbrev globalMap := ContinuousCohomology.map (groupRes e) (coeff e E) 1

theorem localVanish {V W : Type} [Field V] [Field W] (v : ℚ →+* V)
    (j : V →+* W) (i : K →+* W) (z : cocycles E.galoisRepresentation 1)
    (h : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map v) (𝟙 _) 1)
        (π E.galoisRepresentation 1 z) = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map i) (𝟙 _) 1)
      (globalMap e E (π E.galoisRepresentation 1 z)) = 0 := by
  let y := cocyclesMap (groupRes e) (coeff e E) 1 z
  have hy : globalMap e E (π E.galoisRepresentation 1 z) =
      π (E.baseChange K).toAffine.galoisRepresentation 1 y :=
    ConcreteCategory.congr_hom (π_map (groupRes e) (coeff e E) 1) z
  rw [hy, map_π]
  obtain ⟨a, ha⟩ := localPrincipal v j i e.toRingEquiv.toRingHom (groupRes e) (groupRes_spec e) z h
  apply π_eq_zero_of_inhom (X := res (Field.absoluteGaloisGroup.map i : G W →* G K) (E.baseChange K).toAffine.galoisRepresentation) _ (pointRes e E a)
  intro τ
  rw [inhom_cocyclesMap, inhom_map (groupRes e) (coeff e E) z]
  change pointRes e E (inhom _ z _) = _
  rw [ha τ, map_sub, pointRes_action]
  rfl

theorem globalMap_mem (x : E.tateShafarevich) :
    globalMap e E x.val ∈ (E.baseChange K).toAffine.tateShafarevich := by
  obtain ⟨z, hz⟩ := π_one_surjective _ x.val
  constructor
  · apply (mem_tateShafarevich _ _ _ _).mpr
    intro w
    obtain ⟨v, ⟨j⟩⟩ := infinitePlace w
    rw [← hz]
    apply localVanish e E (algebraMap ℚ v.Completion) j (algebraMap K w.Completion) z
    rw [hz]
    exact (mem_tateShafarevich _ _ _ _).mp x.property.1 v
  · apply (mem_tateShafarevich _ _ _ _).mpr
    intro w
    obtain ⟨v, ⟨j⟩⟩ := finitePlace w
    rw [← hz]
    apply localVanish e E (algebraMap ℚ (v.adicCompletion ℚ)) j (algebraMap K (w.adicCompletion K)) z
    rw [hz]
    exact (mem_tateShafarevich _ _ _ _).mp x.property.2 v

def shaRes := ((globalMap e E).hom.toAddMonoidHom.comp E.tateShafarevich.subtype).codRestrict
    (E.baseChange K).toAffine.tateShafarevich (globalMap_mem e E)

theorem kernelPrincipal (x : E.tateShafarevich) (hx : shaRes e E x = 0) :
    ∃ (z : cocycles E.galoisRepresentation 1) (a : E.galoisRepresentation),
      π _ 1 z = x.val ∧ ∀ τ : G K,
        inhom _ z (groupRes e τ) = E.galoisRepresentation.ρ (groupRes e τ) a - a := by
  obtain ⟨z, hz⟩ := π_one_surjective _ x.val
  let y := cocyclesMap (groupRes e) (coeff e E) 1 z
  have hy : π _ 1 y = 0 := by
    change π _ 1 (cocyclesMap _ _ 1 z) = _
    rw [← show globalMap e E (π _ 1 z) = π _ 1 (cocyclesMap _ _ 1 z) from
      ConcreteCategory.congr_hom (π_map (groupRes e) (coeff e E) 1) z, hz]
    exact congrArg Subtype.val hx
  obtain ⟨b, hb⟩ := inhom_of_π_eq_zero y hy
  obtain ⟨a, rfl⟩ := (pointRes_bijective e E).2 b
  refine ⟨z, a, hz, fun τ ↦ (pointRes_bijective e E).1 ?_⟩
  rw [map_sub, pointRes_action]
  exact (inhom_map (groupRes e) (coeff e E) z τ).symm.trans (hb τ)

end
end ShaRestriction

open CategoryTheory WeierstrassCurve TopRep ContinuousCohomology BSDResearch.ShaBridge
open ShaRestriction
private theorem fixesSplittingField {F L : Type} [Field F] [Field L] [Algebra F L] [Normal F L]
    (p : Polynomial F) [Fact ((p.map (algebraMap F L)).Splits)] (g : L ≃ₐ[F] L)
    (h : Polynomial.Gal.restrict p L g = 1) (x : p.SplittingField) :
    g (algebraMap p.SplittingField L x) = algebraMap p.SplittingField L x := by
  exact (g.restrictNormal_commutes p.SplittingField x).symm.trans
    (congrArg (fun t : p.Gal ↦ algebraMap p.SplittingField L (t x)) h)

private theorem restrictionFor (E : WeierstrassCurve.Affine ℚ) (p : Polynomial ℚ) :
    letI : NumberField p.SplittingField := NumberField.of_module_finite ℚ _
    letI : Fact ((p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
    ∃ f : E.tateShafarevich →+ (E.baseChange p.SplittingField).toAffine.tateShafarevich,
      ∀ x, f x = 0 → ∃ (z : cocycles E.galoisRepresentation 1) (a : E.galoisRepresentation),
        π E.galoisRepresentation 1 z = x.val ∧
        ∀ g : Field.absoluteGaloisGroup ℚ, Polynomial.Gal.restrict p (AlgebraicClosure ℚ) g = 1 →
          ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g = E.galoisRepresentation.ρ g a - a := by
  let K := p.SplittingField
  letI : NumberField K := NumberField.of_module_finite ℚ _
  letI : Algebra ℚ (C ℚ) := AlgebraicClosure.instAlgebra ℚ
  letI : Fact ((p.map (algebraMap ℚ (C ℚ))).Splits) := ⟨IsAlgClosed.splits _⟩
  letI : Algebra K (C ℚ) := inferInstanceAs (Algebra p.SplittingField (AlgebraicClosure ℚ))
  letI : IsScalarTower ℚ K (C ℚ) := inferInstanceAs (IsScalarTower ℚ p.SplittingField (AlgebraicClosure ℚ))
  let e := closureEquiv (K := K)
  refine ⟨shaRes e E, fun x hx ↦ ?_⟩
  obtain ⟨z, a, hz, ha⟩ := kernelPrincipal e E x hx
  refine ⟨z, a, hz, fun g hg ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := liftFix e g (fixesSplittingField p g hg)
  exact ha τ

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro E _
  exact restrictionFor E _
