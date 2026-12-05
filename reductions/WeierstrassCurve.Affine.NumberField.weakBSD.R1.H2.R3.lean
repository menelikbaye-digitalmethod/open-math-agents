import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2
-- (the 2-primary part of the Tate-Shafarevich group of E over a number field K is finite).
-- Credit: @ancientastronauttheorist
--
-- Reduction to curves with full rational 2-torsion over fields containing a square root of -1,
-- with the descent along a finite extension of number fields PROVED here.
-- H1 (OPEN, single input): let K be a number field in which -1 is a square and E an elliptic
--     curve over K whose 2-division cubic 4x^3 + b2 x^2 + 2 b4 x + b6 splits over K (that is,
--     all of E[2] is K-rational; K is then totally complex). Then a class of Sha(E/K) killed by
--     2 and divisible by every power of 2 is zero. Equivalent, for these curves, to finiteness
--     of the 2-primary part of Sha. Not known in general; nothing here is claimed as a theorem.
-- H2 (theorem, weak Mordell-Weil / 2-descent, Silverman X.4.2): Sha(E/K)[2] is finite for
--     every elliptic curve over every number field.
-- What main proves, for an arbitrary finite extension L/K of number fields:
--   1. the restriction map Sha(E/K) -> Sha(E_L/L) exists (cocycle dictionary, equivariant
--      identification of geometric points, every completion of L receives a completion of K
--      compatibly, change of embedding of algebraic closures acts trivially on cohomology);
--   2. its kernel is killed by the (finite) index n of Gal(Lbar/L) in Gal(Kbar/K): a crossed
--      homomorphism principal on a subgroup of finite index n has principal n-th multiple
--      (averaging over cosets, no normality needed);
--   3. L is taken to be the splitting field of (2-division cubic) * (X^2 + 1);
--   4. H1 + H2 over L bound the exponent of the 2-primary part of Sha(E_L/L); by 2 the
--      exponent of the 2-primary part of Sha(E/K) is bounded; H2 over K then gives finiteness
--      and the required stabilisation of the counts.
-- The cocycle dictionary follows the merged proof of
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1 by @carterleffen.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    (∃ i : K, i ^ 2 = -1) →
    (∃ e₁ e₂ e₃ : K, ∀ x : K,
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 4 * (x - e₁) * (x - e₂) * (x - e₃)) →
    ∀ x : E.tateShafarevich,
      2 • x = 0 → (∀ j : ℕ, ∃ y : E.tateShafarevich, 2 ^ j • y = x) → x = 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite {x : E.tateShafarevich // 2 • x = 0}

-- --- Part B (worker DICT, worker RES): degree-one continuous cohomology and inhomogeneous
-- cocycles. The inhomogeneous cocycle of a cycle `z` is
-- `σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ`.

section Dict

universe u v


variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

-- DICT. Every class has a cycle representative.
theorem dict_iCycles_injective.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) :
    Function.Injective (C.iCycles i) := by
  let e := Limits.IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (C.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (C.d i (i + 1))) = C.iCycles i :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp _ _ Limits.WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = C.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem dict_d_iCycles.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (z : C.cycles i) : C.d i (i + 1) (C.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (C.iCycles_d i (i + 1)) z

theorem dict_iCycles_toCycles.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (b : C.X i) : C.iCycles (i + 1) (C.toCycles i (i + 1) b) = C.d i (i + 1) b :=
  ConcreteCategory.congr_hom (C.toCycles_i i (i + 1)) b

theorem dict_homologyπ_toCycles.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (b : C.X i) : C.homologyπ (i + 1) (C.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ i (i + 1)) b

theorem dict_surj_aux.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (e' : C.homology (i + 1) ≅ TopModuleCat.coker (C.toCycles i (i + 1)))
    (he' : CategoryStruct.comp (C.homologyπ (i + 1)) e'.hom =
      TopModuleCat.cokerπ (C.toCycles i (i + 1))) :
    Function.Surjective (C.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (C.homologyπ (i + 1) z) = e'.hom x :=
    (ConcreteCategory.congr_hom he' z).trans hz
  calc C.homologyπ (i + 1) z = e'.inv (e'.hom (C.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

theorem dict_zero_aux.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (e' : C.homology (i + 1) ≅ TopModuleCat.coker (C.toCycles i (i + 1)))
    (he' : CategoryStruct.comp (C.homologyπ (i + 1)) e'.hom =
      TopModuleCat.cokerπ (C.toCycles i (i + 1)))
    (z : C.cycles (i + 1)) (h : C.homologyπ (i + 1) z = 0) :
    ∃ b : C.X i, C.toCycles i (i + 1) b = z := by
  have h1 : (C.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (C.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (C.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

theorem dict_homologyπ_surjective.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) :
    Function.Surjective (C.homologyπ (i + 1)) :=
  dict_surj_aux C i _
    (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (C.homologyIsCokernel i (i + 1) (by simp))
      (TopModuleCat.isColimitCoker (C.toCycles i (i + 1))) Limits.WalkingParallelPair.one)

theorem dict_exists_toCycles_of_homologyπ_eq_zero.{w}
    (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) (z : C.cycles (i + 1))
    (h : C.homologyπ (i + 1) z = 0) : ∃ b : C.X i, C.toCycles i (i + 1) b = z :=
  dict_zero_aux C i _
    (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (C.homologyIsCokernel i (i + 1) (by simp))
      (TopModuleCat.isColimitCoker (C.toCycles i (i + 1))) Limits.WalkingParallelPair.one) z h

theorem dict_inv₀ (X : TopRep k G) (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem dict_inv₁ (X : TopRep k G) (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem dict_d₀_apply (X : TopRep k G) (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem dict_d₁_apply (X : TopRep k G) (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem dict_cochain_eq {X : TopRep k G} (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      ((homogeneousCochains X).iCycles 1 z).1 1 y -
        ((homogeneousCochains X).iCycles 1 z).1 1 x := by
  have h := dict_d_iCycles (homogeneousCochains X) 1 z
  have h2 := dict_d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  exact (sub_eq_zero.mp h2.symm)

theorem dict_inhom_cocyclesMap {X : TopRep k G} (φ : H →ₜ* G) (z : cocycles X 1) (τ : H) :
    ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
      (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ =
      ((homogeneousCochains X).iCycles 1 z).1 1 (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]

-- DICT. Every class has a cycle representative.
theorem dict_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  dict_homologyπ_surjective (homogeneousCochains X) 0 x

-- DICT. The inhomogeneous cocycle is a crossed homomorphism.
theorem dict_mul {X : TopRep k G} (z : cocycles X 1) (σ τ : G) :
    ((homogeneousCochains X).iCycles 1 z).1 1 (σ * τ) =
      ((homogeneousCochains X).iCycles 1 z).1 1 σ +
        X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ) := by
  have h1 := dict_cochain_eq z σ (σ * τ)
  have h2 := dict_inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  rw [h2]
  abel

-- DICT. The inhomogeneous cocycle of a multiple.
theorem dict_nsmul {X : TopRep k G} (n : ℕ) (z : cocycles X 1) (σ : G) :
    ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ =
      n • ((homogeneousCochains X).iCycles 1 z).1 1 σ := by
  rw [map_nsmul]
  rfl

-- DICT. A cycle whose class vanishes has a principal inhomogeneous cocycle.
theorem dict_principal_of_zero {X : TopRep k G} (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := dict_exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact dict_iCycles_toCycles _ 0 b
  have h2 := dict_inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  rw [h1, h2]
  exact dict_d₀_apply X b 1 σ

-- DICT. A cycle with principal inhomogeneous cocycle has vanishing class.
theorem dict_zero_of_principal {X : TopRep k G} (z : cocycles X 1) (a : X)
    (h : ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a) : π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show ((homogeneousCochains X).iCycles 1 z).1 1 σ + a = _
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
    apply dict_iCycles_injective
    rw [dict_iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [dict_cochain_eq z x y, h, h]
    refine (dict_d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact dict_homologyπ_toCycles _ 0 b

-- DICT. Restriction along `φ` with the same coefficients: the class of `z` restricts to zero
-- if and only if the inhomogeneous cocycle of `z` is principal along `φ`.
theorem dict_res_zero_iff {X : TopRep k G} (φ : H →ₜ* G) (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0 ↔
      ∃ a : X, ∀ τ : H, ((homogeneousCochains X).iCycles 1 z).1 1 (φ τ) = X.ρ (φ τ) a - a := by
  have hmap : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
    ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z
  rw [hmap]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := dict_principal_of_zero _ h
    exact ⟨a, fun τ ↦ (dict_inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩
  · rintro ⟨a, ha⟩
    exact dict_zero_of_principal _ a fun τ ↦ (dict_inhom_cocyclesMap φ z τ).trans (ha τ)

-- RES. The map on cohomology induced by `φ` and a morphism of coefficients, on cocycles.
theorem dict_map {X : TopRep k G} {Y : TopRep k H} (φ : H →ₜ* G)
    (f : res (φ : H →* G) X ⟶ Y) (z : cocycles X 1) :
    ∃ z' : cocycles Y 1, π Y 1 z' = ContinuousCohomology.map φ f 1 (π X 1 z) ∧
      ∀ τ : H, ((homogeneousCochains Y).iCycles 1 z').1 1 τ =
        f.hom (((homogeneousCochains X).iCycles 1 z).1 1 (φ τ)) := by
  refine ⟨cocyclesMap φ f 1 z, (ConcreteCategory.congr_hom (π_map φ f 1) z).symm,
    fun τ ↦ ?_⟩
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 1) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show f.hom (((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ)) = _
  rw [map_one]

end Dict

-- --- Part B2: field-theory and crossed-homomorphism helpers (complete, from the merged tree)

theorem theta_map_spec {K V : Type} [Field K] [Field V] (f : K →+* V) :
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

theorem theta_transport {F : Type} [Field F] [DecidableEq F] {W₁ W₂ : Affine F}
    (h : W₁ = W₂) :
    ∃ T : W₁.Point →+ W₂.Point, Function.Bijective T ∧
      ∀ (x y : F) (hxy : W₁.Nonsingular x y), ∃ h' : W₂.Nonsingular x y,
        T (Point.some x y hxy) = Point.some x y h' := by
  subst h
  exact ⟨AddMonoidHom.id _, Function.bijective_id, fun _ _ hxy ↦ ⟨hxy, rfl⟩⟩

theorem loct_exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Normal K L] (f g : L →+* M)
    (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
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

-- LOCT helper. The same for the algebraic closure, with the automorphism in the absolute
-- Galois group (this pins the algebra structure of the algebraic closure).
theorem loct_exists_galois_of_ringHom {K M : Type} [Field K] [Field M]
    (f g : AlgebraicClosure K →+* M)
    (hfg : ∀ r : K, g (algebraMap K (AlgebraicClosure K) r) =
      f (algebraMap K (AlgebraicClosure K) r)) :
    ∃ ρ : Field.absoluteGaloisGroup K, ∀ x, g x = f (ρ.toAlgHom x) :=
  loct_exists_algEquiv_of_ringHom f g hfg

-- LOCT helper. Conjugating a principal crossed homomorphism.
theorem loct_crossed_conj {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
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

-- EG (complete). Growth of the 2-power torsion counts once the 2-torsion is finite.
theorem eventual_growth {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0}) :
    let V := {x : A // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
    ∃ N : ℕ, ∀ n ≥ N,
      Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : A // (2 ^ (n+1) : ℕ) • x = 0} =
        2 ^ (Nat.log 2 (Nat.card V)) * Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  dsimp only
  let V := {x : A | (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
  let K (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
  let f (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).comp (K (n+1)).subtype
  have hstep (n : ℕ) : K n ≤ K (n+1) := by
    intro x hx
    change 2 ^ n • x = 0 at hx
    change 2 ^ (n+1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have htwo (n : ℕ) (x : (f n).range) : (2 : ℕ) • x.val = 0 := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    change 2 • (2 ^ n • (y : A)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.property
  have hfinite (n : ℕ) : Finite (f n).range :=
    Finite.of_injective (fun x : (f n).range => (⟨x.val, htwo n x⟩ : {a : A // (2 : ℕ) • a = 0}))
      (fun _ _ h => Subtype.ext (congrArg (fun y : {a : A // (2 : ℕ) • a = 0} => (y : A)) h))
  have hdown (n : ℕ) : (f (n+1)).range ≤ (f n).range := by
    rintro x ⟨y, rfl⟩
    refine ⟨⟨2 • (y : A), ?_⟩, ?_⟩
    · change (2 ^ (n+1) : ℕ) • (2 • (y : A)) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.property
    · change (2 ^ n : ℕ) • (2 • (y : A)) = (2 ^ (n+1) : ℕ) • (y : A)
      rw [← mul_smul, ← pow_succ]
  let size (n : ℕ) := Nat.card (f n).range
  have hanti : Antitone size := antitone_nat_of_succ_le fun n =>
    Nat.card_le_card_of_injective (Set.inclusion (hdown n)) (Set.inclusion_injective _)
  have hrec (n : ℕ) : Nat.card (K (n+1)) = size n * Nat.card (K n) := by
    have hk : (f n).ker = (K n).addSubgroupOf (K (n+1)) := rfl
    have he := AddSubgroup.addSubgroupOfEquivOfLe (hstep n)
    have hcard : Nat.card (f n).ker = Nat.card (K n) := hk ▸ Nat.card_congr he.toEquiv
    have hh := (f n).ker.card_mul_index
    rw [AddSubgroup.index_ker, hcard, mul_comm] at hh
    exact hh.symm
  have hpos (n : ℕ) : Nat.card (K n) ≠ 0 := by
    induction n with
    | zero =>
      have : Subsingleton (K 0) := ⟨fun x y => by
        have hx := x.property
        have hy := y.property
        change (2 ^ 0 : ℕ) • (x : A) = 0 at hx
        change (2 ^ 0 : ℕ) • (y : A) = 0 at hy
        apply Subtype.ext
        simpa using (hx.trans hy.symm)⟩
      simp
    | succ n ih =>
      rw [hrec]
      exact Nat.mul_ne_zero (Nat.card_pos (α := (f n).range)).ne' ih
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty size)
  have hgroup : IsPGroup 2 (Multiplicative (f N).range) := by
    intro x
    refine ⟨1, ?_⟩
    change (2 ^ 1 : ℕ) • x.toAdd = 0
    apply Subtype.ext
    simpa using htwo N x.toAdd
  obtain ⟨r, hr⟩ := hgroup.exists_card_eq
  change size N = 2 ^ r at hr
  have heq (n : ℕ) (hn : N ≤ n) : size n = size N :=
    le_antisymm (hanti hn) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
  have hantiR : Antitone (fun n => (f n).range) := antitone_nat_of_succ_le hdown
  have hstable (n : ℕ) (hn : N ≤ n) : ((f n).range : Set A) = (f N).range := by
    apply (Set.toFinite ((f N).range : Set A)).eq_of_subset_of_card_le (hantiR hn)
    exact (heq n hn).ge
  have hV : ((f N).range : Set A) = V := by
    ext x
    constructor
    · intro hx
      refine ⟨htwo N ⟨x, hx⟩, fun j => ?_⟩
      have hlarge : x ∈ (f (max N j)).range := by
        change x ∈ ((f (max N j)).range : Set A)
        rw [hstable _ (le_max_left N j)]
        exact hx
      obtain ⟨y, hy⟩ := hantiR (le_max_right N j) hlarge
      exact ⟨y.val, hy⟩
    · rintro ⟨ht, hdiv⟩
      obtain ⟨y, rfl⟩ := hdiv N
      refine ⟨⟨y, ?_⟩, rfl⟩
      change (2 ^ (N+1) : ℕ) • y = 0
      rwa [pow_succ', mul_smul]
  have hlog : Nat.log 2 (Nat.card V) = r := by
    have hcard : Nat.card V = 2 ^ r := hV ▸ hr
    rw [hcard, Nat.log_pow (by decide)]
  refine ⟨N, fun n hn => ⟨hpos n, ?_⟩⟩
  change Nat.card (K (n+1)) = 2 ^ (Nat.log 2 (Nat.card V)) * Nat.card (K n)
  rw [hrec, heq n hn, hr, hlog]

-- --- Part C: pure algebra

-- ALG-IDX (worker). A crossed homomorphism that is principal on a subgroup of finite index n
-- has principal n-th multiple.
theorem index_smul_principal {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (S : Subgroup G) (hS : S.index ≠ 0)
    (m : M) (hm : ∀ s ∈ S, c s = act s m - m) :
    ∃ a : M, ∀ g, S.index • c g = act g a - a := by
  classical
  have hfi : S.FiniteIndex := ⟨hS⟩
  let _ : Fintype (G ⧸ S) := Fintype.ofFinite _
  obtain ⟨c', hc'def⟩ : ∃ c' : G → M, ∀ g, c' g = c g - (act g m - m) := ⟨_, fun _ ↦ rfl⟩
  have hc'mul : ∀ a b, c' (a * b) = c' a + act a (c' b) := by
    intro a b
    simp only [hc'def, hc, map_sub, hmul]
    abel
  have hc'S : ∀ s ∈ S, c' s = 0 := by
    intro s hs
    simp only [hc'def, hm s hs, sub_self]
  have hconst : ∀ g g' : G, (g : G ⧸ S) = g' → c' g' = c' g := by
    intro g g' h
    have hs : g⁻¹ * g' ∈ S := QuotientGroup.eq.mp h
    have hg : g' = g * (g⁻¹ * g') := (mul_inv_cancel_left g g').symm
    rw [hg, hc'mul, hc'S _ hs, map_zero, add_zero]
  obtain ⟨b, hb⟩ : ∃ b : M, b = ∑ q : G ⧸ S, c' q.out := ⟨_, rfl⟩
  have hcard : Fintype.card (G ⧸ S) = S.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hact : ∀ x, act x b = b - S.index • c' x := by
    intro x
    have hterm : ∀ q : G ⧸ S, act x (c' q.out) = c' (x • q).out - c' x := by
      intro q
      have h3 : c' (x * q.out) = c' (x • q).out := by
        apply hconst
        have hq : ((x * q.out : G) : G ⧸ S) = x • ((q.out : G) : G ⧸ S) := rfl
        rw [hq, QuotientGroup.out_eq', QuotientGroup.out_eq']
      rw [← h3, hc'mul]
      abel
    rw [hb, map_sum, Finset.sum_congr rfl (fun q _ ↦ hterm q), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, hcard]
    congr 1
    exact Equiv.sum_comp (MulAction.toPerm x) (fun q : G ⧸ S ↦ c' q.out)
  refine ⟨S.index • m - b, fun g ↦ ?_⟩
  have hcg : c g = c' g + (act g m - m) := by rw [hc'def, sub_add_cancel]
  rw [hcg, smul_add, map_sub, map_nsmul, hact, smul_sub]
  abel

-- ALG-BND (worker). Finite 2-torsion and no nonzero infinitely 2-divisible 2-torsion class:
-- the 2-primary part has bounded exponent.
theorem bounded_of_no_div {B : Type*} [AddCommGroup B]
    (hfin : Finite {x : B // 2 • x = 0})
    (hdiv : ∀ x : B, 2 • x = 0 → (∀ j : ℕ, ∃ y : B, 2 ^ j • y = x) → x = 0) :
    ∃ N : ℕ, ∀ (m : ℕ) (x : B), 2 ^ m • x = 0 → 2 ^ N • x = 0 := by
  obtain ⟨N, hN⟩ := eventual_growth hfin
  have hV : Nat.card {x : B // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : B, (2 ^ j : ℕ) • y = x} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨⟨0, by simp, fun _ ↦ ⟨0, by simp⟩⟩⟩⟩
    rw [hdiv a.1 a.2.1 a.2.2, hdiv b.1 b.2.1 b.2.2]
  have hstep : ∀ m, N ≤ m → ∀ x : B, (2 ^ (m + 1) : ℕ) • x = 0 → (2 ^ m : ℕ) • x = 0 := by
    intro m hm x hx
    obtain ⟨hne, heq⟩ := hN m hm
    rw [hV, Nat.log_one_right, pow_zero, one_mul] at heq
    have hfin' : Finite {x : B // (2 ^ (m + 1) : ℕ) • x = 0} :=
      Nat.finite_of_card_ne_zero (heq ▸ hne)
    let i : {x : B // (2 ^ m : ℕ) • x = 0} → {x : B // (2 ^ (m + 1) : ℕ) • x = 0} :=
      fun y ↦ ⟨y.1, by rw [pow_succ', mul_smul, y.2, smul_zero]⟩
    have hinj : Function.Injective i := fun a b h ↦ by
      have h1 := congrArg Subtype.val h
      exact Subtype.ext h1
    obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le heq.le).2 ⟨x, hx⟩
    have hyx : y.1 = x := congrArg Subtype.val hy
    rw [← hyx]
    exact y.2
  refine ⟨N, fun m ↦ ?_⟩
  induction m with
  | zero =>
    intro x hx
    simp only [pow_zero, one_smul] at hx
    simp [hx]
  | succ m ih =>
    intro x hx
    by_cases hm : N ≤ m
    · exact ih x (hstep m hm x hx)
    · obtain ⟨k, hk⟩ : ∃ k, N = k + (m + 1) := ⟨N - (m + 1), by omega⟩
      rw [hk, pow_add, mul_smul, hx, smul_zero]

-- ALG-STAB (worker). Kernel killed by n > 0, target 2-primary part of bounded exponent, finite
-- 2-torsion of the source: the counts of 2^n-torsion of the source are nonzero and stabilise.
-- ALG-STAB helper. A 2-power torsion element whose order divides n * 2^N is killed by 2^(N+n).
theorem algstab_kill {A : Type*} [AddCommGroup A] (n N m : ℕ) (hn : 0 < n) (x : A)
    (hm : (2 ^ m : ℕ) • x = 0) (hk : (n * 2 ^ N) • x = 0) : (2 ^ (N + n) : ℕ) • x = 0 := by
  obtain ⟨k, -, hk2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero hm)
  have hd : 2 ^ k ∣ n * 2 ^ N := hk2 ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  have hle : k ≤ N + n := by
    by_contra hlt
    have h1 : 2 ^ (n + 1) * 2 ^ N ∣ n * 2 ^ N := by
      rw [← pow_add]
      exact (pow_dvd_pow 2 (by omega)).trans hd
    have h2 : 2 ^ (n + 1) ∣ n := Nat.dvd_of_mul_dvd_mul_right (by positivity) h1
    have h3 : 2 ^ (n + 1) ≤ n := Nat.le_of_dvd hn h2
    have h4 : n < 2 ^ n := Nat.lt_two_pow_self
    have h5 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hk2]
  exact pow_dvd_pow 2 hle

-- ALG-STAB (worker). Kernel killed by n > 0, target 2-primary part of bounded exponent, finite
-- 2-torsion of the source: the counts of 2^n-torsion of the source are nonzero and stabilise.
theorem stabilizes_of_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (n : ℕ) (hn : 0 < n) (hker : ∀ x, f x = 0 → n • x = 0)
    (hB : ∃ N : ℕ, ∀ (m : ℕ) (x : B), 2 ^ m • x = 0 → 2 ^ N • x = 0)
    (h2 : Finite {x : A // 2 • x = 0}) :
    ∃ N, ∀ n, N ≤ n → Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : A // (2 ^ (n + 1) : ℕ) • x = 0} = Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  obtain ⟨N, hN⟩ := hB
  obtain ⟨N0, hN0⟩ := eventual_growth h2
  have key (m : ℕ) (x : A) (hm : (2 ^ m : ℕ) • x = 0) : (2 ^ (N + n) : ℕ) • x = 0 := by
    have hf : (2 ^ m : ℕ) • f x = 0 := by rw [← map_nsmul, hm, map_zero]
    have hf2 : f ((2 ^ N : ℕ) • x) = 0 := by rw [map_nsmul]; exact hN m (f x) hf
    have hk : (n * 2 ^ N) • x = 0 := by rw [mul_nsmul']; exact hker _ hf2
    exact algstab_kill n N m hn x hm hk
  refine ⟨max (N + n) N0, fun k hk => ⟨(hN0 k (le_of_max_le_right hk)).1, ?_⟩⟩
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  constructor
  · intro hx
    have h0 := key (k + 1) x hx
    obtain ⟨c, hc⟩ := pow_dvd_pow 2 (le_of_max_le_left hk)
    rw [hc, mul_nsmul, h0, nsmul_zero]
  · intro hx
    rw [pow_succ, mul_nsmul, hx, nsmul_zero]

-- --- Part D: field theory of a finite extension L/K of number fields

-- THETA-BIJ (worker). A ring hom between the algebraic closures over K → L is bijective.
theorem theta_bijective (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (g : AlgebraicClosure K →+* AlgebraicClosure L)
    (hg : ∀ r : K, g (algebraMap K (AlgebraicClosure K) r) =
      algebraMap L (AlgebraicClosure L) (algebraMap K L r)) : Function.Bijective g := by
  refine ⟨g.injective, fun y ↦ ?_⟩
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  let g' : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { g with
      commutes' := fun r ↦ (hg r).trans
        (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) r).symm }
  let h : AlgebraicClosure L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨x, hx⟩ := (Algebra.IsAlgebraic.algHom_bijective (g'.comp h)).2 y
  exact ⟨h x, hx⟩

-- THETA (worker). The geometric points of E over the two algebraic closures, identified
-- equivariantly.
-- THETA helper. The embedding of algebraic closures over K → L is a K-algebra isomorphism
-- intertwining the Galois actions.
theorem theta_ex_algEquiv (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∃ e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L, ∀ τ x,
      e ((Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom x) = τ.toAlgHom (e x) := by
  obtain ⟨g₀, hK, h⟩ := theta_map_spec (algebraMap K L)
  have := Algebra.IsAlgebraic.trans K L (AlgebraicClosure L)
  have hc : ∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
      algebraMap K (AlgebraicClosure L) r := fun r ↦
    (hK r).trans (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) r).symm
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := { g₀ with commutes' := hc }
  exact ⟨.ofBijective g (Algebra.IsAlgebraic.algHom_bijective₂ IsAlgClosed.lift g).2, h⟩

-- THETA (worker). The geometric points of E over the two algebraic closures, identified
-- equivariantly.
theorem exists_theta (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (E : WeierstrassCurve.Affine K) :
    ∃ Θ : (E⁄(AlgebraicClosure K)).Point →+ ((E⁄L)⁄(AlgebraicClosure L)).Point,
      Function.Bijective Θ ∧
      ∀ (τ : Field.absoluteGaloisGroup L) (P : (E⁄(AlgebraicClosure K)).Point),
        Θ (Point.map (W' := E)
            (Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom P) =
          Point.map (W' := E⁄L) τ.toAlgHom (Θ P) := by
  obtain ⟨e, he⟩ := theta_ex_algEquiv K L
  refine ⟨Point.map (W' := E) e.toAlgHom, ⟨Point.map_injective _, fun Q ↦
    ⟨_, (Point.map_map (W' := E) e.symm.toAlgHom _ Q).trans ?_⟩⟩, fun τ ↦ ?_⟩
  · rw [AlgEquiv.comp_symm]
    cases Q <;> rfl
  rintro (_ | ⟨x, y, h⟩)
  · rfl
  exact (Point.some.injEq ..).mpr ⟨he τ x, he τ y⟩

-- IDX (worker, doubled). The image of the absolute Galois group of L has finite index.
-- IDX2 helper. A ring hom between the algebraic closures over K → L is bijective.
theorem idx2_bijective (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (g : AlgebraicClosure K →+* AlgebraicClosure L)
    (hg : ∀ r : K, g (algebraMap K (AlgebraicClosure K) r) =
      algebraMap L (AlgebraicClosure L) (algebraMap K L r)) : Function.Bijective g := by
  refine ⟨g.injective, fun y ↦ ?_⟩
  have : Algebra.IsAlgebraic K (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K L _
  let h : AlgebraicClosure L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let g' : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { g with commutes' := fun r ↦ (hg r).trans (IsScalarTower.algebraMap_apply K L _ r).symm }
  obtain ⟨x, hx⟩ := (Algebra.IsAlgebraic.algHom_bijective (g'.comp h)).2 y
  exact ⟨h x, hx⟩

-- IDX2 helper. An element of G_K fixing the image of L lies in the image of G_L.
theorem idx2_mem_of_fix (K L : Type) [Field K] [Field L] [Algebra K L]
    (g₀ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hg₀ : ∀ (τ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
      g₀ ((Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom x) = τ.toAlgHom (g₀ x))
    (hbij : Function.Bijective g₀) (σ : Field.absoluteGaloisGroup K)
    (hσ : ∀ l : L, σ.toAlgHom ((RingEquiv.ofBijective g₀ hbij).symm
      (algebraMap L (AlgebraicClosure L) l)) =
        (RingEquiv.ofBijective g₀ hbij).symm (algebraMap L (AlgebraicClosure L) l)) :
    σ ∈ (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range := by
  let e := RingEquiv.ofBijective g₀ hbij
  let σ' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ
  let τ' : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L :=
    AlgEquiv.ofRingEquiv (f := e.symm.trans (σ'.toRingEquiv.trans e)) (fun l ↦ by
      show e (σ'.toAlgHom (e.symm (algebraMap L _ l))) = algebraMap L _ l
      exact (congrArg e (hσ l)).trans (e.apply_symm_apply _))
  refine ⟨τ', ?_⟩
  apply AlgEquiv.ext
  intro x
  apply hbij.1
  have h := hg₀ τ' x
  refine h.trans ?_
  show e (σ'.toAlgHom (e.symm (e x))) = g₀ (σ'.toAlgHom x)
  rw [e.symm_apply_apply]
  rfl

-- IDX (worker IDX2). The image of the absolute Galois group of L has finite index.
theorem range_index_ne_zero (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range.index ≠ 0 := by
  obtain ⟨g₀, hK, hg₀⟩ := theta_map_spec (algebraMap K L)
  have hbij := idx2_bijective K L g₀ hK
  let e := RingEquiv.ofBijective g₀ hbij
  let ι : L →+* AlgebraicClosure K := e.symm.toRingHom.comp (algebraMap L (AlgebraicClosure L))
  let R := (Field.absoluteGaloisGroup.map (algebraMap K L) :
    Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range
  have fix : ∀ σ : Field.absoluteGaloisGroup K, σ ∈ R ↔ ∀ l, σ.toAlgHom (ι l) = ι l := by
    intro σ
    constructor
    · rintro ⟨τ, rfl⟩ l
      apply hbij.1
      have h1 : g₀ (ι l) = algebraMap L (AlgebraicClosure L) l := e.apply_symm_apply _
      refine (hg₀ τ (ι l)).trans ?_
      rw [h1]
      exact τ.toAlgHom.commutes l
    · intro h
      exact idx2_mem_of_fix K L g₀ hg₀ hbij σ h
  let φ : Field.absoluteGaloisGroup K → (L →+* AlgebraicClosure K) :=
    fun σ ↦ σ.toAlgHom.toRingHom.comp ι
  have hφ : ∀ σ σ' : Field.absoluteGaloisGroup K, φ σ = φ σ' ↔ σ⁻¹ * σ' ∈ R := by
    intro σ σ'
    let s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ
    let s' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ'
    rw [fix]
    constructor
    · intro h l
      have h1 : s (ι l) = s' (ι l) := RingHom.congr_fun h l
      show s.symm (s' (ι l)) = ι l
      rw [← h1]
      exact s.symm_apply_apply _
    · intro h
      apply RingHom.ext
      intro l
      have h1 : s.symm (s' (ι l)) = ι l := h l
      exact ((AlgEquiv.symm_apply_eq s).mp h1).symm
  let ψ : Field.absoluteGaloisGroup K ⧸ R → (L →+* AlgebraicClosure K) :=
    Quotient.lift (s := QuotientGroup.leftRel R) φ
      (fun a b hab ↦ (hφ a b).mpr (QuotientGroup.leftRel_apply.mp hab))
  have hinj : Function.Injective ψ := by
    intro x y hxy
    induction x using QuotientGroup.induction_on
    induction y using QuotientGroup.induction_on
    exact QuotientGroup.eq.mpr ((hφ _ _).mp hxy)
  have : Finite (Field.absoluteGaloisGroup K ⧸ R) := Finite.of_injective ψ hinj
  exact Subgroup.index_ne_zero_of_finite

-- SPLIT (worker, doubled). A finite extension over which the 2-division cubic splits and -1
-- is a square.
theorem split2_cubic (K : Type) [Field K] (b c d : K) (h4 : (4 : K) ≠ 0) :
    ∃ x y z : AlgebraicClosure K, ∀ t : AlgebraicClosure K,
      4 * t ^ 3 + algebraMap K (AlgebraicClosure K) b * t ^ 2 +
        algebraMap K (AlgebraicClosure K) c * t + algebraMap K (AlgebraicClosure K) d =
          4 * (t - x) * (t - y) * (t - z) := by
  let P : Cubic K := ⟨4, b, c, d⟩
  have ha : P.a ≠ 0 := h4
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three
    (φ := algebraMap K (AlgebraicClosure K)) ha).mp (IsAlgClosed.splits _)
  have hP := Cubic.eq_prod_three_roots ha h3
  refine ⟨x, y, z, fun t ↦ ?_⟩
  have h := congrArg (Polynomial.eval t) hP
  simp [P, Cubic.toPoly, Cubic.map] at h
  rw [map_ofNat] at h
  linear_combination h

theorem exists_split_field (K : Type) [Field K] [NumberField K]
    (E : WeierstrassCurve.Affine K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      (∃ i : L, i ^ 2 = -1) ∧
      ∃ e₁ e₂ e₃ : L, ∀ x : L,
        4 * x ^ 3 + (E⁄L).b₂ * x ^ 2 + 2 * (E⁄L).b₄ * x + (E⁄L).b₆ =
          4 * (x - e₁) * (x - e₂) * (x - e₃) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (k := AlgebraicClosure K) (-1) (n := 2)
    (by norm_num)
  obtain ⟨x, y, z, hxyz⟩ := split2_cubic K E.b₂ (2 * E.b₄) E.b₆ (by norm_num)
  let L := IntermediateField.adjoin K ({i, x, y, z} : Set (AlgebraicClosure K))
  have hfd : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun a _ ↦ Algebra.IsIntegral.isIntegral a
  have hnf : NumberField L := NumberField.of_module_finite K L
  have hmem : ∀ a ∈ ({i, x, y, z} : Set (AlgebraicClosure K)), a ∈ L :=
    fun a ha ↦ IntermediateField.subset_adjoin K _ ha
  refine ⟨L, inferInstance, hnf, inferInstance, ⟨⟨i, hmem i (by simp)⟩, ?_⟩,
    ⟨x, hmem x (by simp)⟩, ⟨y, hmem y (by simp)⟩, ⟨z, hmem z (by simp)⟩, fun t ↦ ?_⟩
  · apply (algebraMap L (AlgebraicClosure K)).injective
    rw [map_pow, map_neg, map_one]
    exact hi
  · have h := hxyz t.1
    rw [map_mul, map_ofNat] at h
    have e2 : (E⁄L).b₂ = algebraMap K L E.b₂ := WeierstrassCurve.map_b₂ _ _
    have e4 : (E⁄L).b₄ = algebraMap K L E.b₄ := WeierstrassCurve.map_b₄ _ _
    have e6 : (E⁄L).b₆ = algebraMap K L E.b₆ := WeierstrassCurve.map_b₆ _ _
    apply (algebraMap L (AlgebraicClosure K)).injective
    rw [e2, e4, e6]
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat,
      ← IsScalarTower.algebraMap_apply]
    exact h

-- --- Part E: local fields

-- LOCF (worker, doubled). Every finite completion of L receives a finite completion of K,
-- compatibly with K → L.
theorem locf2_comap_ne_bot (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  exact Ideal.comap_ne_bot_of_integral_mem hx0 hx
    (Algebra.IsIntegral.isIntegral (R := 𝓞 K) x)

theorem exists_ringHom_adicCompletion (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (j : v.adicCompletion K →+* w.adicCompletion L),
      ∀ r : K, j (algebraMap K (v.adicCompletion K) r) =
        algebraMap L (w.adicCompletion L) (algebraMap K L r) := by
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)), Ideal.comap_isPrime _ _,
      locf2_comap_ne_bot K L w⟩
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hc := (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K L v w).continuous
  refine ⟨v, (HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom _ hc).comp
      (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom), fun r => ?_⟩
  apply HeightOneSpectrum.adicCompletion.ext
  change UniformSpace.Completion.mapRingHom _ hc
      ((algebraMap K (WithVal (v.valuation K)) r : WithVal (v.valuation K)) :
        UniformSpace.Completion (WithVal (v.valuation K))) =
    ((algebraMap L (WithVal (w.valuation L)) (algebraMap K L r) : WithVal (w.valuation L)) :
        UniformSpace.Completion (WithVal (w.valuation L)))
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

-- LOCI (worker). Every infinite completion of L receives an infinite completion of K,
-- compatibly with K → L.
-- LOCI (worker). Every infinite completion of L receives an infinite completion of K,
-- compatibly with K → L.
theorem exists_ringHom_completion (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w : InfinitePlace L) :
    ∃ (v : InfinitePlace K) (j : v.Completion →+* w.Completion),
      ∀ r : K, j (algebraMap K v.Completion r) =
        algebraMap L w.Completion (algebraMap K L r) := by
  let v : InfinitePlace K := w.comap (algebraMap K L)
  have : w.LiesOver v := ⟨rfl⟩
  refine ⟨v, NumberField.LiesOver.completionMap, fun r ↦ ?_⟩
  have h : algebraMap K v.Completion r =
      ((WithAbs.toAbs v.1 r : WithAbs v.1) : v.Completion) := rfl
  rw [h, NumberField.LiesOver.completionMap_coe]
  apply InfinitePlace.Completion.ext
  rw [InfinitePlace.Completion.algebraMap_toCompletion, UniformSpace.Completion.algebraMap_def]
  simp [WithAbs.algebraMap_left_apply, WithAbs.algebraMap_right_apply]

-- LOCT (worker). If the class of z dies in H^1(G_V, E(Kbar)) and V maps to W, then the
-- inhomogeneous cocycle of z is principal along ANY map ψ : G_W → G_K that is the restriction
-- along some embedding g₁ of algebraic closures extending K → V → W.
theorem local_transfer {K : Type} [Field K] (E : WeierstrassCurve.Affine K)
    (z : cocycles (galoisRepresentation E) 1)
    (V W : Type) [Field V] [Field W] [Algebra K V] (j : V →+* W)
    (ψ : Field.absoluteGaloisGroup W → Field.absoluteGaloisGroup K)
    (g₁ : AlgebraicClosure K →+* AlgebraicClosure W)
    (hg₁ : ∀ r : K, g₁ (algebraMap K (AlgebraicClosure K) r) =
      algebraMap W (AlgebraicClosure W) (j (algebraMap K V r)))
    (hψ : ∀ (τ : Field.absoluteGaloisGroup W) (x : AlgebraicClosure K),
      g₁ ((ψ τ).toAlgHom x) = τ.toAlgHom (g₁ x))
    (hV : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (π (galoisRepresentation E) 1 z) = 0) :
    ∃ a : (E⁄(AlgebraicClosure K)).Point, ∀ τ : Field.absoluteGaloisGroup W,
      ((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1 (ψ τ) =
        Point.map (W' := E) (ψ τ).toAlgHom a - a := by
  obtain ⟨(Q : (E⁄(AlgebraicClosure K)).Point), hQ⟩ :=
    (dict_res_zero_iff (Field.absoluteGaloisGroup.map (algebraMap K V)) z).mp hV
  obtain ⟨gV, hgV₀, hgV⟩ := theta_map_spec (algebraMap K V)
  obtain ⟨gj, hgj₀, hgj⟩ := theta_map_spec j
  obtain ⟨ρ', hρ⟩ := loct_exists_galois_of_ringHom (K := K) g₁ (gj.comp gV) (fun r ↦ by
    rw [RingHom.comp_apply, hgV₀, hgj₀, hg₁])
  refine ⟨Point.map (W' := E) (ρ'⁻¹⁻¹).toAlgHom (Q +
    show (E⁄(AlgebraicClosure K)).Point from
      ((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1 ρ'⁻¹), fun τ ↦ ?_⟩
  have h1 : ψ τ * ρ' = ρ' * Field.absoluteGaloisGroup.map (algebraMap K V)
      (Field.absoluteGaloisGroup.map j τ) := by
    apply AlgEquiv.ext
    intro x
    apply g₁.injective
    show g₁ ((ψ τ).toAlgHom (ρ'.toAlgHom x)) = g₁ (ρ'.toAlgHom
      ((Field.absoluteGaloisGroup.map (algebraMap K V)
        (Field.absoluteGaloisGroup.map j τ)).toAlgHom x))
    rw [hψ, ← hρ, ← hρ]
    show τ.toAlgHom (gj (gV x)) = gj (gV ((Field.absoluteGaloisGroup.map (algebraMap K V)
      (Field.absoluteGaloisGroup.map j τ)).toAlgHom x))
    rw [hgV, hgj]
  have hrs : Field.absoluteGaloisGroup.map (algebraMap K V) (Field.absoluteGaloisGroup.map j τ) *
      ρ'⁻¹ = ρ'⁻¹ * ψ τ := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h1, mul_inv_cancel_right]
  exact loct_crossed_conj (M := (E⁄(AlgebraicClosure K)).Point)
    (fun a : Field.absoluteGaloisGroup K ↦ Point.map (W' := E) a.toAlgHom)
    (fun a b m ↦ (Point.map_map (W' := E) b.toAlgHom a.toAlgHom m).symm)
    (fun m ↦ Point.map_id' m)
    (fun σ ↦ ((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1 σ)
    (fun a b ↦ dict_mul z a b) _ ρ'⁻¹ (ψ τ) hrs Q (hQ _)

-- --- Part F: the restriction map on Sha

-- RES (worker). The restriction map on H^1, computed on inhomogeneous cocycles.
-- RES (worker). The restriction map on H^1, computed on inhomogeneous cocycles.
theorem exists_restriction (K L : Type) [Field K] [Field L] [Algebra K L]
    (E : WeierstrassCurve.Affine K)
    (Θ : (E⁄(AlgebraicClosure K)).Point →+ ((E⁄L)⁄(AlgebraicClosure L)).Point)
    (hΘ : ∀ (τ : Field.absoluteGaloisGroup L) (P : (E⁄(AlgebraicClosure K)).Point),
      Θ (Point.map (W' := E) (Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom P) =
        Point.map (W' := E⁄L) τ.toAlgHom (Θ P)) :
    ∃ r : continuousCohomology 1 (galoisRepresentation E) →+
        continuousCohomology 1 (galoisRepresentation (E⁄L)),
      ∀ z : cocycles (galoisRepresentation E) 1,
        ∃ z' : cocycles (galoisRepresentation (E⁄L)) 1,
          π (galoisRepresentation (E⁄L)) 1 z' = r (π (galoisRepresentation E) 1 z) ∧
          ∀ τ : Field.absoluteGaloisGroup L,
            ((homogeneousCochains (galoisRepresentation (E⁄L))).iCycles 1 z').1 1 τ =
              Θ (((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1
                (Field.absoluteGaloisGroup.map (algebraMap K L) τ)) := by
  have hdisc : DiscreteTopology (galoisRepresentation E).V :=
    ⟨(galoisRepresentation E).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  let F : res (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) (galoisRepresentation E) ⟶
      galoisRepresentation (E⁄L) :=
    ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup L))
      { toLinearMap := Θ.toIntLinearMap
        cont := continuous_of_discreteTopology
        isIntertwining' := fun τ ↦ by
          ext P
          exact hΘ τ P }
  refine ⟨(ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
    F 1).hom.toAddMonoidHom, fun z ↦ ?_⟩
  obtain ⟨z', h1, h2⟩ := dict_map (Field.absoluteGaloisGroup.map (algebraMap K L)) F z
  exact ⟨z', h1, h2⟩

-- MEM1 (worker). One place: if the class of z dies over V and V maps to the extension Lw of L
-- compatibly with K → L, then the class of the restricted cycle z' dies over Lw.
theorem mem_local (K L : Type) [Field K] [Field L] [Algebra K L]
    (E : WeierstrassCurve.Affine K)
    (Θ : (E⁄(AlgebraicClosure K)).Point →+ ((E⁄L)⁄(AlgebraicClosure L)).Point)
    (hΘ : ∀ (τ : Field.absoluteGaloisGroup L) (P : (E⁄(AlgebraicClosure K)).Point),
      Θ (Point.map (W' := E) (Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom P) =
        Point.map (W' := E⁄L) τ.toAlgHom (Θ P))
    (z : cocycles (galoisRepresentation E) 1) (z' : cocycles (galoisRepresentation (E⁄L)) 1)
    (hz' : ∀ τ : Field.absoluteGaloisGroup L,
      ((homogeneousCochains (galoisRepresentation (E⁄L))).iCycles 1 z').1 1 τ =
        Θ (((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1
          (Field.absoluteGaloisGroup.map (algebraMap K L) τ)))
    (Lw V : Type) [Field Lw] [Field V] {_ : Algebra L Lw} {_ : Algebra K V} (j : V →+* Lw)
    (hj : ∀ r : K, j (algebraMap K V r) = algebraMap L Lw (algebraMap K L r))
    (hV : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (π (galoisRepresentation E) 1 z) = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap L Lw))
      (𝟙 _) 1).hom (π (galoisRepresentation (E⁄L)) 1 z') = 0 := by
  obtain ⟨gw, hgwK, hgw⟩ := theta_map_spec (algebraMap L Lw)
  obtain ⟨g₀, hg₀K, hg₀⟩ := theta_map_spec (algebraMap K L)
  obtain ⟨a, ha⟩ := local_transfer E z V Lw j
    (fun τ ↦ Field.absoluteGaloisGroup.map (algebraMap K L)
      (Field.absoluteGaloisGroup.map (algebraMap L Lw) τ)) (gw.comp g₀)
    (fun r ↦ by rw [RingHom.comp_apply, hg₀K, hgwK, hj])
    (fun τ x ↦ by rw [RingHom.comp_apply, RingHom.comp_apply, hg₀, hgw]) hV
  refine (dict_res_zero_iff (Field.absoluteGaloisGroup.map (algebraMap L Lw)) z').mpr
    ⟨Θ a, fun τ ↦ ?_⟩
  rw [hz', ha τ, map_sub, hΘ]
  rfl

-- MEM (worker). The restriction of a locally trivial class is locally trivial.
-- MEM (worker). The restriction of a locally trivial class is locally trivial.
theorem res_mem_sha (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (E : WeierstrassCurve.Affine K)
    (Θ : (E⁄(AlgebraicClosure K)).Point →+ ((E⁄L)⁄(AlgebraicClosure L)).Point)
    (hΘ : ∀ (τ : Field.absoluteGaloisGroup L) (P : (E⁄(AlgebraicClosure K)).Point),
      Θ (Point.map (W' := E) (Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom P) =
        Point.map (W' := E⁄L) τ.toAlgHom (Θ P))
    (r : continuousCohomology 1 (galoisRepresentation E) →+
        continuousCohomology 1 (galoisRepresentation (E⁄L)))
    (hr : ∀ z : cocycles (galoisRepresentation E) 1,
        ∃ z' : cocycles (galoisRepresentation (E⁄L)) 1,
          π (galoisRepresentation (E⁄L)) 1 z' = r (π (galoisRepresentation E) 1 z) ∧
          ∀ τ : Field.absoluteGaloisGroup L,
            ((homogeneousCochains (galoisRepresentation (E⁄L))).iCycles 1 z').1 1 τ =
              Θ (((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1
                (Field.absoluteGaloisGroup.map (algebraMap K L) τ)))
    (x : continuousCohomology 1 (galoisRepresentation E)) (hx : x ∈ E.tateShafarevich) :
    r x ∈ WeierstrassCurve.Affine.tateShafarevich (E⁄L) := by
  obtain ⟨z, rfl⟩ := dict_surjective _ x
  obtain ⟨z', hz'π, hz'⟩ := hr z
  rw [← hz'π]
  refine ⟨(mem_tateShafarevich _ _ _ _).mpr fun w ↦ ?_,
    (mem_tateShafarevich _ _ _ _).mpr fun w ↦ ?_⟩
  · obtain ⟨v, j, hj⟩ := exists_ringHom_completion K L w
    exact mem_local K L E Θ hΘ z z' hz' w.Completion v.Completion j hj
      ((mem_tateShafarevich _ _ _ _).mp hx.1 v)
  · obtain ⟨v, j, hj⟩ := exists_ringHom_adicCompletion K L w
    exact mem_local K L E Θ hΘ z z' hz' (w.adicCompletion L)
      (v.adicCompletion K) j hj ((mem_tateShafarevich _ _ _ _).mp hx.2 v)

-- KER (worker). The kernel of the restriction map is killed by the index.
-- KER (worker). The kernel of the restriction map is killed by the index.
theorem index_smul_of_res_eq_zero (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (E : WeierstrassCurve.Affine K)
    (Θ : (E⁄(AlgebraicClosure K)).Point →+ ((E⁄L)⁄(AlgebraicClosure L)).Point)
    (hbij : Function.Bijective Θ)
    (hΘ : ∀ (τ : Field.absoluteGaloisGroup L) (P : (E⁄(AlgebraicClosure K)).Point),
      Θ (Point.map (W' := E) (Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom P) =
        Point.map (W' := E⁄L) τ.toAlgHom (Θ P))
    (r : continuousCohomology 1 (galoisRepresentation E) →+
        continuousCohomology 1 (galoisRepresentation (E⁄L)))
    (hr : ∀ z : cocycles (galoisRepresentation E) 1,
        ∃ z' : cocycles (galoisRepresentation (E⁄L)) 1,
          π (galoisRepresentation (E⁄L)) 1 z' = r (π (galoisRepresentation E) 1 z) ∧
          ∀ τ : Field.absoluteGaloisGroup L,
            ((homogeneousCochains (galoisRepresentation (E⁄L))).iCycles 1 z').1 1 τ =
              Θ (((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1
                (Field.absoluteGaloisGroup.map (algebraMap K L) τ)))
    (x : continuousCohomology 1 (galoisRepresentation E)) (hx : r x = 0) :
    (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range.index • x = 0 := by

  obtain ⟨z, rfl⟩ := dict_surjective (galoisRepresentation E) x
  obtain ⟨z', hz'π, hz'⟩ := hr z
  obtain ⟨m', hm'⟩ := dict_principal_of_zero z' (hz'π.trans hx)
  obtain ⟨m, rfl⟩ := hbij.2 m'
  have hprin : ∀ τ : Field.absoluteGaloisGroup L,
      ((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1
          (Field.absoluteGaloisGroup.map (algebraMap K L) τ) =
        Point.map (W' := E) (Field.absoluteGaloisGroup.map (algebraMap K L) τ).toAlgHom m - m := by
    intro τ
    apply hbij.1
    rw [← hz' τ, hm' τ, map_sub, hΘ]
    rfl
  obtain ⟨a, ha⟩ := index_smul_principal
    (fun σ : Field.absoluteGaloisGroup K ↦ Point.map (W' := E) σ.toAlgHom)
    (fun a b P ↦ (Point.map_map (W' := E) b.toAlgHom a.toAlgHom P).symm)
    (fun P ↦ Point.map_id' P)
    (fun σ ↦ ((homogeneousCochains (galoisRepresentation E)).iCycles 1 z).1 1 σ)
    (fun a b ↦ dict_mul z a b)
    (Field.absoluteGaloisGroup.map (algebraMap K L) :
      Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range
    (range_index_ne_zero K L)
    m (by rintro _ ⟨τ, rfl⟩; exact hprin τ)
  have h0 : π (galoisRepresentation E) 1
      ((Field.absoluteGaloisGroup.map (algebraMap K L) :
        Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K).range.index • z) = 0 :=
    dict_zero_of_principal _ a (fun σ ↦ (dict_nsmul _ z σ).trans (ha σ))
  rw [← h0]
  exact (map_nsmul (ConcreteCategory.hom (π (galoisRepresentation E) 1)) _ z).symm

-- --- Part G: assembly (complete)

theorem sha_descent (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (E : WeierstrassCurve.Affine K) :
    ∃ (f : E.tateShafarevich →+ WeierstrassCurve.Affine.tateShafarevich (E⁄L)) (n : ℕ),
      0 < n ∧ ∀ x, f x = 0 → n • x = 0 := by
  obtain ⟨Θ, hbij, hΘ⟩ := exists_theta K L E
  obtain ⟨r, hr⟩ := exists_restriction K L E Θ hΘ
  refine ⟨(r.comp E.tateShafarevich.subtype).codRestrict _
    fun x ↦ res_mem_sha K L E Θ hΘ r hr x.1 x.2, _,
    Nat.pos_of_ne_zero (range_index_ne_zero K L), fun x hx ↦ ?_⟩
  have h0 : r x.1 = 0 := congrArg Subtype.val hx
  exact Subtype.ext (index_smul_of_res_eq_zero K L E Θ hbij hΘ r hr x.1 h0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.H2 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨L, _, _, _, hi, he⟩ := exists_split_field K E
  have hEL : (E⁄L).IsElliptic := (inferInstance : (WeierstrassCurve.map E (algebraMap K L)).IsElliptic)
  obtain ⟨f, n, hn, hf⟩ := sha_descent K L E
  have hb := bounded_of_no_div (h2 L (E⁄L)) (fun x hx hd ↦ h1 L (E⁄L) hi he x hx hd)
  exact stabilizes_of_hom f n hn hf hb (h2 K E)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3
