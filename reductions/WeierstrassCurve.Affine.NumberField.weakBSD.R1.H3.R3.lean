import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3.R3 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R1.H3
-- (over a number field K: L(E/K,s) continues, and its order at s = 1 is the growth exponent of
--  #(E(K)/2^n) * #Sha(E/K)[2^n]).
--
-- Notation in H2, H3. A cycle z of degree 1 has the inhomogeneous cocycle c z : G_K → E(Kbar).
--   Sel n z : c z takes values in E[2^n] and the class of z in H^1(K, E) lies in Sha(E/K).
--   R n z w : c z - c w is the coboundary of a point of E[2^n].
--   Reps n F: F is a finite complete irredundant system of representatives of Sel n modulo R n,
--             so F.card is the order of the 2^n-Selmer group of E over K.
-- H1 (OPEN, Hasse-Weil conjecture): L(E/K, s) has a meromorphic continuation.
-- H2 (OPEN, upper bound): the order a of L at s = 1 is a natural number and
--     #Sel_{2^(n+1)} ≤ 2^a * #Sel_{2^n} for large n: corank of the 2-power Selmer group ≤ a.
-- H3 (OPEN, lower bound): 2^a * #Sel_{2^n} ≤ #Sel_{2^(n+1)} for large n: corank ≥ a.
-- What main proves: the full 2^n-descent sequence over K as a count,
--     #Sel_{2^n}(E/K) = #(E(K)/2^n E(K)) * #Sha(E/K)[2^n]   for every n.
-- No local fields are needed: Sha-membership is carried through on both sides. The surjection
-- onto Sha(E/K)[2^n] uses divisibility of E(Kbar) by 2^n and coboundary cycles; the Kummer part
-- uses Galois descent of points. Known cases (from memory; see the PR): H1 over Q and real quadratic
-- fields (modularity), H2 + H3 over Q in analytic rank at most 1 (Gross-Zagier, Kolyvagin).
-- Credit: @ancientastronauttheorist. The cocycle dictionary follows the merged proof of
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1 (@carterleffen).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let c := fun (z : cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K) ↦
      ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ
    let Sel := fun (n : ℕ) (z : cocycles E.galoisRepresentation 1) ↦
      (∀ σ, 2 ^ n • c z σ = 0) ∧ π E.galoisRepresentation 1 z ∈ E.tateShafarevich
    let R := fun (n : ℕ) (z w : cocycles E.galoisRepresentation 1) ↦
      ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ, c z σ - c w σ = E.galoisRepresentation.ρ σ T - T
    let Reps := fun (n : ℕ) (F : Finset (cocycles E.galoisRepresentation 1)) ↦
      (∀ z ∈ F, Sel n z) ∧ (∀ z, Sel n z → ∃ w ∈ F, R n z w) ∧
        ∀ z ∈ F, ∀ w ∈ F, R n z w → z = w
    ∃ a : ℕ, meromorphicOrderAt L 1 = a ∧
      ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ G.card ≤ 2 ^ a * F.card

def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    let c := fun (z : cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K) ↦
      ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ
    let Sel := fun (n : ℕ) (z : cocycles E.galoisRepresentation 1) ↦
      (∀ σ, 2 ^ n • c z σ = 0) ∧ π E.galoisRepresentation 1 z ∈ E.tateShafarevich
    let R := fun (n : ℕ) (z w : cocycles E.galoisRepresentation 1) ↦
      ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ, c z σ - c w σ = E.galoisRepresentation.ρ σ T - T
    let Reps := fun (n : ℕ) (F : Finset (cocycles E.galoisRepresentation 1)) ↦
      (∀ z ∈ F, Sel n z) ∧ (∀ z, Sel n z → ∃ w ∈ F, R n z w) ∧
        ∀ z ∈ F, ∀ w ∈ F, R n z w → z = w
    ∃ N, ∀ n, N ≤ n → ∃ F G, Reps n F ∧ Reps (n + 1) G ∧ 2 ^ a * F.card ≤ G.card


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

-- ===== NEW HELPERS (sorried in the skeleton) =====

section Glue

-- CADD. The inhomogeneous cocycle is additive in the cycle, and determines it.
-- CADD. The inhomogeneous cocycle is additive in the cycle, and determines it.
theorem c_sub {k : Type*} {G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : TopRep k G} (z w : cocycles X 1) (σ : G) :
    ((homogeneousCochains X).iCycles 1 (z - w)).1 1 σ =
      ((homogeneousCochains X).iCycles 1 z).1 1 σ -
        ((homogeneousCochains X).iCycles 1 w).1 1 σ := by
  rw [map_sub]
  rfl

theorem c_injective {k : Type*} {G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep k G} (z : cocycles X 1)
    (h : ∀ σ : G, ((homogeneousCochains X).iCycles 1 z).1 1 σ = 0) : z = 0 := by
  apply dict_iCycles_injective (homogeneousCochains X) 1
  rw [map_zero]
  apply Subtype.ext
  ext x y
  rw [dict_cochain_eq z x y, h, h, sub_zero]
  rfl

-- DIV. Geometric points are divisible by every power of 2.
theorem dvb_four_ne_zero {Ω : Type*} [Field Ω] (h2 : (2 : Ω) ≠ 0) : (4 : Ω) ≠ 0 := by
  have : (4 : Ω) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

theorem dvb_equation_iff {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) (h2 : (2 : Ω) ≠ 0) (x y : Ω) :
    W.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hb2 hb4 hb6
  rw [Affine.equation_iff]
  constructor
  · intro h
    linear_combination 4 * h + x ^ 2 * hb2 + 2 * x * hb4 + hb6
  · intro h
    apply mul_left_cancel₀ (dvb_four_ne_zero h2)
    linear_combination h - x ^ 2 * hb2 - 2 * x * hb4 - hb6

theorem dvb_Δ_eq {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have h8 := W.b_relation
  rw [WeierstrassCurve.Δ, hb2, hb4, hb6] at *
  linear_combination (-4 * (e₁ + e₂ + e₃) ^ 2) * h8

theorem dvb_exists_half {Ω : Type*} [Field Ω] {W : Affine Ω} [W.IsElliptic] {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) (h2 : (2 : Ω) ≠ 0)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) {x y : Ω} (h : W.Nonsingular x y)
    {s₁ s₂ s₃ : Ω} (hs₁ : s₁ ^ 2 = x - e₁) (hs₂ : s₂ ^ 2 = x - e₂) (hs₃ : s₃ ^ 2 = x - e₃)
    (hy : 2 * y + W.a₁ * x + W.a₃ = 2 * (s₁ * s₂ * s₃)) :
    ∃ hQ : W.Nonsingular (x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃)
      ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * (x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃) + W.a₃) / 2),
      2 • Affine.Point.some _ _ hQ = Affine.Point.some x y h := by
  have heqiff := dvb_equation_iff hb2 hb4 hb6 h2
  obtain rfl : e₁ = x - s₁ ^ 2 := by rw [hs₁]; ring
  obtain rfl : e₂ = x - s₂ ^ 2 := by rw [hs₂]; ring
  obtain rfl : e₃ = x - s₃ ^ 2 := by rw [hs₃]; ring
  have h4 := dvb_four_ne_zero h2
  obtain ⟨α, hα⟩ : ∃ α, W.a₁ = 2 * α := ⟨W.a₁ / 2, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β, W.a₃ = 2 * β := ⟨W.a₃ / 2, by field_simp⟩
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hb2 hb4
  rw [hα] at hb2
  rw [hα, hβ] at hb4
  have ha2 : W.a₂ = -(x - s₁ ^ 2 + (x - s₂ ^ 2) + (x - s₃ ^ 2)) - α ^ 2 :=
    mul_left_cancel₀ h4 (by linear_combination hb2)
  have ha4 : W.a₄ = (x - s₁ ^ 2) * (x - s₂ ^ 2) + (x - s₁ ^ 2) * (x - s₃ ^ 2) +
      (x - s₂ ^ 2) * (x - s₃ ^ 2) - 2 * α * β :=
    mul_left_cancel₀ h2 (by linear_combination hb4)
  have hyv : y = s₁ * s₂ * s₃ - α * x - β := by
    rw [hα, hβ] at hy
    exact mul_left_cancel₀ h2 (by linear_combination hy)
  set xQ := x + s₁ * s₂ + s₁ * s₃ + s₂ * s₃ with hxQ
  have hYQ : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * xQ + W.a₃) / 2 =
      (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - α * xQ - β := by
    rw [hα, hβ]
    field_simp
    ring
  set yQ := (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) - (W.a₁ * xQ + W.a₃) / 2 with hyQ
  have hsum : ∀ {a b : Ω}, a ^ 2 ≠ b ^ 2 → a + b ≠ 0 := by
    intro a b hab h0
    apply hab
    rw [eq_neg_of_add_eq_zero_left h0]
    ring
  have hP : (s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hsum fun hh ↦ h12 ?_) (hsum fun hh ↦ h13 ?_))
      (hsum fun hh ↦ h23 ?_) <;> rw [hh]
  have hEq : W.Equation xQ yQ := by
    rw [heqiff, hYQ, hα, hβ, hxQ]
    ring
  have hQ : W.Nonsingular xQ yQ :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp hEq
  have hD : yQ - W.negY xQ yQ = 2 * ((s₁ + s₂) * (s₁ + s₃) * (s₂ + s₃)) := by
    rw [Affine.negY, hYQ, hα, hβ]
    ring
  have hne : yQ ≠ W.negY xQ yQ := fun hh ↦ by
    have h0 : yQ - W.negY xQ yQ = 0 := sub_eq_zero.mpr hh
    rw [hD] at h0
    exact mul_ne_zero h2 hP h0
  have hL : W.slope xQ xQ yQ yQ = s₁ + s₂ + s₃ - α := by
    rw [Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne), hD, ha2, ha4, hYQ, hα,
      hxQ]
    ring
  refine ⟨hQ, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
  simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hL]
  constructor
  · rw [ha2, hα, hxQ]
    ring
  · rw [ha2, hYQ, hyv, hα, hβ, hxQ]
    ring

theorem dvb_exists_vieta {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (c₂ c₁ c₀ : Ω) :
    ∃ e₁ e₂ e₃ : Ω, c₂ = -(e₁ + e₂ + e₃) ∧ c₁ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ ∧
      c₀ = -(e₁ * e₂ * e₃) := by
  obtain ⟨e₁, h₁⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)
    (by rw [Polynomial.degree_cubic one_ne_zero]; norm_num)
  obtain ⟨e₂, h₂⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 2 + Polynomial.C (c₂ + e₁) * Polynomial.X +
      Polynomial.C (c₁ + e₁ * c₂ + e₁ ^ 2))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h₁ h₂
  refine ⟨e₁, e₂, -c₂ - e₁ - e₂, by ring, ?_, ?_⟩
  · linear_combination h₂
  · linear_combination h₁ - e₁ * h₂

theorem dvb_two_nsmul_eq {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {W : Affine Ω} [W.IsElliptic]
    (h2 : (2 : Ω) ≠ 0) (P : W.Point) : ∃ Q : W.Point, 2 • Q = P := by
  obtain ⟨e₁, e₂, e₃, h₂, h₁, h₀⟩ := dvb_exists_vieta (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)
  have h4 := dvb_four_ne_zero h2
  rw [div_eq_iff h4] at h₂ h₀
  rw [div_eq_iff h2] at h₁
  have hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃) := by linear_combination h₂
  have hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by linear_combination h₁
  have hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃) := by linear_combination h₀
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have h12 : e₁ ≠ e₂ := by
    rintro rfl
    apply hΔ
    rw [dvb_Δ_eq hb2 hb4 hb6]
    ring
  have h13 : e₁ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [dvb_Δ_eq hb2 hb4 hb6]
    ring
  have h23 : e₂ ≠ e₃ := by
    rintro rfl
    apply hΔ
    rw [dvb_Δ_eq hb2 hb4 hb6]
    ring
  cases P with
  | zero => exact ⟨0, smul_zero 2⟩
  | some x y h =>
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₁) two_pos
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₂) two_pos
    obtain ⟨s₃, hs₃⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₃) two_pos
    have heq := (dvb_equation_iff hb2 hb4 hb6 h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = (2 * (s₁ * s₂ * s₃)) ^ 2 := by
      rw [heq, ← hs₁, ← hs₂, ← hs₃]
      ring
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hy | hy
    · obtain ⟨hQ, hQ2⟩ := dvb_exists_half hb2 hb4 hb6 h2 h12 h13 h23 h hs₁ hs₂ hs₃ hy
      exact ⟨_, hQ2⟩
    · have hs₁' : (-s₁) ^ 2 = x - e₁ := by rw [neg_sq, hs₁]
      obtain ⟨hQ, hQ2⟩ :=
        dvb_exists_half hb2 hb4 hb6 h2 h12 h13 h23 h hs₁' hs₂ hs₃ (by rw [hy]; ring)
      exact ⟨_, hQ2⟩

-- DIV. Over the algebraic closure every point is divisible by every power of 2.

-- DIV. Geometric points are divisible by every power of 2.
theorem div_two_pow (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (n : ℕ) (Q : E.galoisRepresentation) :
    ∃ Q' : E.galoisRepresentation, 2 ^ n • Q' = Q := by
  show ∃ Q' : (E⁄(AlgebraicClosure K)).Point, 2 ^ n • Q' = Q
  have h2 : (2 : AlgebraicClosure K) ≠ 0 := two_ne_zero
  have hE : (E⁄(AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (E.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  have key : ∀ (m : ℕ) (P : (E⁄(AlgebraicClosure K)).Point),
      ∃ P' : (E⁄(AlgebraicClosure K)).Point, 2 ^ m • P' = P := by
    intro m
    induction m with
    | zero => exact fun P ↦ ⟨P, by rw [pow_zero, one_smul]⟩
    | succ m ih =>
      intro P
      obtain ⟨Y, hY⟩ := dvb_two_nsmul_eq h2 P
      obtain ⟨P', hP'⟩ := ih Y
      exact ⟨P', by rw [pow_succ', mul_smul, hP', hY]⟩
  exact key n Q

-- IOTA. Rational points inside geometric points: injective, image = Galois-fixed points.
-- IOTA helper. Galois descent of points along a Galois extension L of a field F.
theorem iota_descent {F : Type} [Field F] [DecidableEq F] (E : WeierstrassCurve.Affine F)
    (L : Type) [Field L] [Algebra F L] [DecidableEq L] [IsGalois F L] :
    ∃ ι : E.Point →+ Affine.Point (E⁄L),
      Function.Injective ι ∧
      (∀ (σ : L ≃ₐ[F] L) (P : E.Point), Affine.Point.map (W' := E) σ.toAlgHom (ι P) = ι P) ∧
      (∀ X : Affine.Point (E⁄L),
        (∀ σ : L ≃ₐ[F] L, Affine.Point.map (W' := E) σ.toAlgHom X = X) →
          ∃ R : E.Point, ι R = X) := by
  refine ⟨Affine.Point.map (W' := E) (F := F) (Algebra.ofId F L),
    Affine.Point.map_injective _, fun σ P => ?_, fun X hX => ?_⟩
  · refine (Affine.Point.map_map (W' := E) (f := Algebra.ofId F L) (g := σ.toAlgHom)
      (P : (E⁄F).Point)).trans ?_
    rw [Subsingleton.elim (σ.toAlgHom.comp (Algebra.ofId F L)) (Algebra.ofId F L)]
    rfl
  · rcases X with _ | ⟨x, y, h⟩
    · exact ⟨0, rfl⟩
    · have hxy : ∀ σ : L ≃ₐ[F] L, σ x = x ∧ σ y = y := fun σ => by
        have hσ := hX σ
        rw [Affine.Point.map_some, Affine.Point.some.injEq] at hσ
        exact hσ
      obtain ⟨a, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ => (hxy σ).1
      obtain ⟨b, rfl⟩ :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun σ => (hxy σ).2
      have h' : (E⁄F).Nonsingular a b :=
        (E.baseChange_nonsingular (Algebra.ofId F L).injective a b).mp h
      exact ⟨Affine.Point.some a b h', rfl⟩

-- IOTA. Rational points inside geometric points: injective, image = Galois-fixed points.
theorem exists_iota (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    ∃ ι : E.Point →+ E.galoisRepresentation,
      Function.Injective ι ∧
      (∀ (σ : Field.absoluteGaloisGroup K) (P : E.Point),
        E.galoisRepresentation.ρ σ (ι P) = ι P) ∧
      (∀ Q : E.galoisRepresentation,
        (∀ σ : Field.absoluteGaloisGroup K, E.galoisRepresentation.ρ σ Q = Q) →
          ∃ P : E.Point, ι P = Q) := by
  have : Algebra.IsSeparable K (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois K (AlgebraicClosure K) := IsGalois.mk
  obtain ⟨ι, hinj, hfix, hdesc⟩ := iota_descent E (AlgebraicClosure K)
  exact ⟨ι, hinj, fun σ P => hfix σ P, fun Q hQ => hdesc Q hQ⟩

-- COB. Every geometric point has a coboundary cycle.
-- COB helpers. Galois orbits of geometric points are locally constant.
theorem cob_coordinate_locallyConstant {K : Type*} [Field K] (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) ↦ σ x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := stabilizer_isOpen_of_isIntegral (K := K) x
  have hc : Continuous (fun τ : Gal(AlgebraicClosure K/K) ↦ σ⁻¹ * τ) :=
    continuous_const.mul continuous_id
  have h := (ho.preimage hc).mem_nhds (x := σ) (by simp)
  filter_upwards [h] with τ ht
  change ((σ⁻¹ * τ) x) = x at ht
  simpa using congrArg σ ht

theorem cob_orbit_locallyConstant {K : Type*} [Field K] (E : WeierstrassCurve.Affine K)
    (Q : Affine.Point (E⁄(AlgebraicClosure K))) :
    IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦
      Affine.Point.map (W' := E) σ.toAlgHom Q) := by
  cases Q with
  | zero => exact IsLocallyConstant.const _
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(cob_coordinate_locallyConstant x).eventually_eq σ,
      (cob_coordinate_locallyConstant y).eventually_eq σ] with τ hx hy
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

-- COB helper. A point with continuous orbit map has a cycle whose cocycle is its coboundary.
theorem cob_of_continuous {k : Type*} {G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep k G) (a : X) (hc : Continuous fun x : G ↦ X.ρ x a) :
    ∃ z : cocycles X 1, ∀ σ : G,
      ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a := by
  let b : (homogeneousCochains X).X 0 := ⟨⟨fun x ↦ X.ρ x a, hc⟩, fun g ↦ by
    ext x
    show X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ x a
    have h := congrArg (fun f ↦ f a) (map_mul X.ρ g (g⁻¹ * x))
    rw [mul_inv_cancel_left] at h
    exact h.symm⟩
  refine ⟨(homogeneousCochains X).toCycles 0 1 b, fun σ ↦ ?_⟩
  rw [dict_iCycles_toCycles, dict_d₀_apply]
  simp [b]

theorem exists_coboundary (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) (a : E.galoisRepresentation) :
    ∃ z : cocycles E.galoisRepresentation 1, ∀ σ : Field.absoluteGaloisGroup K,
      ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ =
        E.galoisRepresentation.ρ σ a - a := by
  have hl : IsLocallyConstant (fun σ : Field.absoluteGaloisGroup K ↦
      E.galoisRepresentation.ρ σ a) := cob_orbit_locallyConstant E a
  exact cob_of_continuous E.galoisRepresentation a hl.continuous

-- GRP1. A finite set of coset representatives counts the relative index.
-- GRP1. A finite set of coset representatives counts the relative index.
theorem card_reps {A : Type*} [AddCommGroup A] (B Z : AddSubgroup A) (F : Finset A)
    (h1 : ∀ z ∈ F, z ∈ Z) (h2 : ∀ z ∈ Z, ∃ w ∈ F, z - w ∈ B)
    (h3 : ∀ z ∈ F, ∀ w ∈ F, z - w ∈ B → z = w) : F.card = B.relIndex Z := by
  let f : F → Z ⧸ B.addSubgroupOf Z := fun w ↦ QuotientAddGroup.mk ⟨w.1, h1 w.1 w.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨w, hw⟩ ⟨v, hv⟩ h
      have h' := QuotientAddGroup.eq.1 h
      rw [AddSubgroup.mem_addSubgroupOf] at h'
      have hvw : v - w ∈ B := by
        rw [sub_eq_neg_add]
        exact h'
      exact Subtype.ext (h3 v hv w hw hvw).symm
    · intro q
      induction q using QuotientAddGroup.induction_on with
      | H z =>
        obtain ⟨w, hw, hzw⟩ := h2 z.1 z.2
        refine ⟨⟨w, hw⟩, QuotientAddGroup.eq.2 ?_⟩
        rw [AddSubgroup.mem_addSubgroupOf]
        show -w + z.1 ∈ B
        rw [← sub_eq_neg_add]
        exact hzw
  rw [AddSubgroup.relIndex, AddSubgroup.index, ← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_eq_fintype_card, Fintype.card_coe]

-- GRP2. Relative index of a kernel is the cardinality of the image.
-- GRP2. Relative index of a kernel is the cardinality of the image.
theorem relIndex_eq_card_of_surj {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    (K Z : AddSubgroup A) (hKZ : K ≤ Z) (f : A → C)
    (hadd : ∀ z ∈ Z, ∀ w ∈ Z, f (z - w) = f z - f w)
    (hsurj : ∀ x : C, ∃ z ∈ Z, f z = x) (hker : ∀ z ∈ Z, f z = 0 ↔ z ∈ K) :
    K.relIndex Z = Nat.card C := by
  have _ : K ≤ Z := hKZ
  have h0 : f 0 = 0 := by
    have h := hadd 0 (zero_mem Z) 0 (zero_mem Z)
    rwa [sub_self, sub_self] at h
  have hneg : ∀ w ∈ Z, f (-w) = -f w := by
    intro w hw
    have h := hadd 0 (zero_mem Z) w hw
    rwa [zero_sub, h0, zero_sub] at h
  let φ : Z →+ C :=
    { toFun := fun z ↦ f z.1
      map_zero' := h0
      map_add' := by
        intro z w
        have h := hadd z.1 z.2 (-w.1) (neg_mem w.2)
        rw [sub_neg_eq_add, hneg w.1 w.2, sub_neg_eq_add] at h
        exact h }
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨z, hz, hzx⟩ := hsurj x
    exact ⟨⟨z, hz⟩, hzx⟩
  have hk : φ.ker = K.addSubgroupOf Z := by
    ext z
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    exact hker z.1 z.2
  rw [AddSubgroup.relIndex, AddSubgroup.index]
  exact Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)).toEquiv

-- GRP3. A correspondence compatible with two subgroups identifies the two quotient counts.
-- GRP3. A correspondence compatible with two subgroups identifies the two quotient counts.
theorem relIndex_eq_card_of_rel {A M : Type*} [AddCommGroup A] [AddCommGroup M]
    (B K : AddSubgroup A) (I : AddSubgroup M) (r : M → A → Prop)
    (htot : ∀ P, ∃ z ∈ K, r P z) (hsurj : ∀ z ∈ K, ∃ P, r P z)
    (hcompat : ∀ P P' z z', z ∈ K → z' ∈ K → r P z → r P' z' → (P - P' ∈ I ↔ z - z' ∈ B)) :
    B.relIndex K = Nat.card (M ⧸ I) := by
  choose φ hφK hφr using htot
  have key : ∀ P P' : M, (QuotientAddGroup.mk P : M ⧸ I) = QuotientAddGroup.mk P' ↔
      (QuotientAddGroup.mk (⟨φ P, hφK P⟩ : K) : K ⧸ B.addSubgroupOf K) =
        QuotientAddGroup.mk (⟨φ P', hφK P'⟩ : K) := by
    intro P P'
    rw [QuotientAddGroup.eq, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    show -P + P' ∈ I ↔ -φ P + φ P' ∈ B
    rw [neg_add_eq_sub, neg_add_eq_sub]
    exact hcompat P' P (φ P') (φ P) (hφK P') (hφK P) (hφr P') (hφr P)
  let f : M ⧸ I → K ⧸ B.addSubgroupOf K :=
    Quotient.lift (fun P ↦ (QuotientAddGroup.mk (⟨φ P, hφK P⟩ : K) : K ⧸ B.addSubgroupOf K))
      (fun P P' h ↦ (key P P').1 (Quotient.sound h))
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · induction x using QuotientAddGroup.induction_on with
      | H P =>
        induction y using QuotientAddGroup.induction_on with
        | H P' => exact (key P P').2 hxy
    · induction y using QuotientAddGroup.induction_on with
      | H z =>
        obtain ⟨P, hP⟩ := hsurj z.1 z.2
        refine ⟨QuotientAddGroup.mk P, ?_⟩
        show (QuotientAddGroup.mk (⟨φ P, hφK P⟩ : K) : K ⧸ B.addSubgroupOf K) = QuotientAddGroup.mk z
        rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
        show -φ P + z.1 ∈ B
        rw [neg_add_eq_sub]
        exact (hcompat P P z.1 (φ P) z.2 (hφK P) hP (hφr P)).1 (by rw [sub_self]; exact zero_mem I)
  rw [AddSubgroup.relIndex, AddSubgroup.index]
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

-- SUB. The three subgroups of the group of cycles: Selmer cycles Z, those with trivial class
-- in H^1(E) (K), and coboundaries of 2^n-torsion points (B).
-- SUB. The inhomogeneous cocycle of zero, of a negative and of a sum.
theorem sub_c_zero {k : Type*} {G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep k G} (σ : G) :
    ((homogeneousCochains X).iCycles 1 (0 : cocycles X 1)).1 1 σ = 0 := by
  have h := c_sub (0 : cocycles X 1) 0 σ
  rw [sub_zero, sub_self] at h
  exact h

theorem sub_c_neg {k : Type*} {G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep k G} (z : cocycles X 1) (σ : G) :
    ((homogeneousCochains X).iCycles 1 (-z)).1 1 σ =
      -((homogeneousCochains X).iCycles 1 z).1 1 σ := by
  have h := c_sub (0 : cocycles X 1) z σ
  rw [zero_sub, sub_c_zero, zero_sub] at h
  exact h

theorem sub_c_add {k : Type*} {G : Type*} [Ring k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep k G} (z w : cocycles X 1) (σ : G) :
    ((homogeneousCochains X).iCycles 1 (z + w)).1 1 σ =
      ((homogeneousCochains X).iCycles 1 z).1 1 σ +
        ((homogeneousCochains X).iCycles 1 w).1 1 σ := by
  have h := c_sub z (-w) σ
  rw [sub_neg_eq_add, sub_c_neg, sub_neg_eq_add] at h
  exact h

-- SUB. The Selmer cycles form a subgroup.
theorem sub_exists_Z (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (n : ℕ) :
    ∃ Zn : AddSubgroup (cocycles E.galoisRepresentation 1),
      ∀ z, z ∈ Zn ↔ (∀ σ : Field.absoluteGaloisGroup K,
          2 ^ n • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ = 0) ∧
        π E.galoisRepresentation 1 z ∈ E.tateShafarevich := by
  refine ⟨{
      carrier := {z | (∀ σ : Field.absoluteGaloisGroup K,
          2 ^ n • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ = 0) ∧
        π E.galoisRepresentation 1 z ∈ E.tateShafarevich},
      add_mem' := ?_,
      zero_mem' := ?_,
      neg_mem' := ?_ }, fun z ↦ Iff.rfl⟩
  · intro z w hz hw
    refine ⟨fun σ ↦ ?_, ?_⟩
    · rw [sub_c_add, smul_add, hz.1 σ, hw.1 σ, add_zero]
    · rw [map_add]
      exact AddSubgroup.add_mem _ hz.2 hw.2
  · refine ⟨fun σ ↦ ?_, ?_⟩
    · rw [sub_c_zero, smul_zero]
    · rw [map_zero]
      exact zero_mem _
  · intro z hz
    refine ⟨fun σ ↦ ?_, ?_⟩
    · rw [sub_c_neg, smul_neg, hz.1 σ, neg_zero]
    · rw [map_neg]
      exact AddSubgroup.neg_mem _ hz.2

-- SUB. Coboundaries of 2^n-torsion points form a subgroup.
theorem sub_exists_B (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) (n : ℕ) :
    ∃ Bn : AddSubgroup (cocycles E.galoisRepresentation 1),
      ∀ z, z ∈ Bn ↔ ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ : Field.absoluteGaloisGroup K,
          ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ =
            E.galoisRepresentation.ρ σ T - T := by
  refine ⟨{
      carrier := {z | ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ : Field.absoluteGaloisGroup K,
          ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ =
            E.galoisRepresentation.ρ σ T - T},
      add_mem' := ?_,
      zero_mem' := ?_,
      neg_mem' := ?_ }, fun z ↦ Iff.rfl⟩
  · rintro z w ⟨T, hT, hzT⟩ ⟨T', hT', hwT'⟩
    refine ⟨T + T', by rw [smul_add, hT, hT', add_zero], fun σ ↦ ?_⟩
    rw [sub_c_add, hzT σ, hwT' σ, map_add]
    abel
  · refine ⟨0, smul_zero _, fun σ ↦ ?_⟩
    rw [sub_c_zero, map_zero, sub_zero]
  · rintro z ⟨T, hT, hzT⟩
    refine ⟨-T, by rw [smul_neg, hT, neg_zero], fun σ ↦ ?_⟩
    rw [sub_c_neg, hzT σ, map_neg]
    abel

-- SUB. The three subgroups of the group of cycles: Selmer cycles Z, those with trivial class
-- in H^1(E) (K), and coboundaries of 2^n-torsion points (B).
theorem exists_subgroups (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (n : ℕ) :
    ∃ Zn Kn Bn : AddSubgroup (cocycles E.galoisRepresentation 1),
      (∀ z, z ∈ Zn ↔ (∀ σ : Field.absoluteGaloisGroup K,
          2 ^ n • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ = 0) ∧
        π E.galoisRepresentation 1 z ∈ E.tateShafarevich) ∧
      (∀ z, z ∈ Kn ↔ z ∈ Zn ∧ π E.galoisRepresentation 1 z = 0) ∧
      (∀ z, z ∈ Bn ↔ ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ : Field.absoluteGaloisGroup K,
          ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ =
            E.galoisRepresentation.ρ σ T - T) := by
  obtain ⟨Zn, hZ⟩ := sub_exists_Z K E n
  obtain ⟨Bn, hB⟩ := sub_exists_B K E n
  refine ⟨Zn, {
      carrier := {z | z ∈ Zn ∧ π E.galoisRepresentation 1 z = 0},
      add_mem' := ?_,
      zero_mem' := ?_,
      neg_mem' := ?_ }, Bn, hZ, fun z ↦ Iff.rfl, hB⟩
  · rintro z w ⟨hz, hz0⟩ ⟨hw, hw0⟩
    refine ⟨Zn.add_mem hz hw, ?_⟩
    rw [map_add, hz0, hw0, add_zero]
  · exact ⟨Zn.zero_mem, map_zero _⟩
  · rintro z ⟨hz, hz0⟩
    refine ⟨Zn.neg_mem hz, ?_⟩
    rw [map_neg, hz0, neg_zero]

-- SURJ. Every class killed by 2^n is the class of a cycle with values killed by 2^n.
-- SURJ. Every class killed by 2^n is the class of a cycle with values killed by 2^n.
theorem sel_surj (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (n : ℕ)
    (x : continuousCohomology 1 E.galoisRepresentation) (hx : (2 ^ n : ℕ) • x = 0) :
    ∃ z : cocycles E.galoisRepresentation 1, π E.galoisRepresentation 1 z = x ∧
      ∀ σ : Field.absoluteGaloisGroup K,
        2 ^ n • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ = 0 := by
  obtain ⟨z₀, rfl⟩ := dict_surjective E.galoisRepresentation x
  have h0 : π E.galoisRepresentation 1 ((2 ^ n : ℕ) • z₀) = 0 := by
    rw [map_nsmul]
    exact hx
  obtain ⟨Q, hQ⟩ := dict_principal_of_zero _ h0
  obtain ⟨Q', rfl⟩ := div_two_pow K E n Q
  obtain ⟨w, hw⟩ := exists_coboundary K E Q'
  have hw0 : π E.galoisRepresentation 1 w = 0 := dict_zero_of_principal w Q' hw
  refine ⟨z₀ - w, by rw [map_sub, hw0, sub_zero], fun σ ↦ ?_⟩
  rw [c_sub, smul_sub, hw σ, ← dict_nsmul, hQ σ, smul_sub, map_nsmul, sub_self]

-- SHA. Z / K has the cardinality of Sha[2^n].
theorem relIndex_K_Z (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (n : ℕ)
    (Zn Kn : AddSubgroup (cocycles E.galoisRepresentation 1))
    (hZ : ∀ z, z ∈ Zn ↔ (∀ σ : Field.absoluteGaloisGroup K,
          2 ^ n • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ = 0) ∧
        π E.galoisRepresentation 1 z ∈ E.tateShafarevich)
    (hK : ∀ z, z ∈ Kn ↔ z ∈ Zn ∧ π E.galoisRepresentation 1 z = 0) :
    Kn.relIndex Zn = Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} := by
  have hc : ∀ z ∈ Zn, (2 ^ n : ℕ) • π E.galoisRepresentation 1 z = 0 := by
    intro z hz
    have h0 : (2 ^ n : ℕ) • z = 0 := by
      apply c_injective
      intro σ
      rw [dict_nsmul]
      exact ((hZ z).1 hz).1 σ
    rw [← map_nsmul, h0, map_zero]
  let C := (nsmulAddMonoidHom (2 ^ n) : E.tateShafarevich →+ E.tateShafarevich).ker
  have hC : Nat.card C = Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply])
  rw [← hC]
  let f : cocycles E.galoisRepresentation 1 → C := fun z ↦
    if h : π E.galoisRepresentation 1 z ∈ E.tateShafarevich ∧
        (2 ^ n : ℕ) • π E.galoisRepresentation 1 z = 0 then
      ⟨⟨π E.galoisRepresentation 1 z, h.1⟩, by
        rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
        exact Subtype.ext h.2⟩
    else 0
  have hf : ∀ z, z ∈ Zn → ((f z : E.tateShafarevich) :
      continuousCohomology 1 E.galoisRepresentation) = π E.galoisRepresentation 1 z := by
    intro z hz
    have h : π E.galoisRepresentation 1 z ∈ E.tateShafarevich ∧
        (2 ^ n : ℕ) • π E.galoisRepresentation 1 z = 0 := ⟨((hZ z).1 hz).2, hc z hz⟩
    simp only [f, dif_pos h]
  refine relIndex_eq_card_of_surj Kn Zn (fun z hz ↦ ((hK z).1 hz).1) f ?_ ?_ ?_
  · intro z hz w hw
    have hzw : z - w ∈ Zn := Zn.sub_mem hz hw
    apply Subtype.ext
    apply Subtype.ext
    rw [AddSubgroup.coe_sub, AddSubgroup.coe_sub, hf _ hzw, hf z hz, hf w hw, map_sub]
  · rintro ⟨⟨y, hy⟩, hk⟩
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hk
    have hk' : (2 ^ n : ℕ) • y = 0 := congrArg Subtype.val hk
    obtain ⟨z, hz, hz2⟩ := sel_surj K E n y hk'
    have hzZ : z ∈ Zn := (hZ z).2 ⟨hz2, by rw [hz]; exact hy⟩
    refine ⟨z, hzZ, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rw [hf z hzZ]
    exact hz
  · intro z hz
    rw [hK z]
    constructor
    · intro h
      refine ⟨hz, ?_⟩
      rw [← hf z hz, h]
      rfl
    · rintro ⟨-, h⟩
      apply Subtype.ext
      apply Subtype.ext
      rw [hf z hz, h]
      rfl

-- KUM. K / B has the cardinality of E(K) / 2^n E(K)  (Kummer map: bijective onto K / B).
-- KUM. K / B has the cardinality of E(K) / 2^n E(K)  (Kummer map: bijective onto K / B).
theorem relIndex_B_K (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (n : ℕ)
    (Zn Kn Bn : AddSubgroup (cocycles E.galoisRepresentation 1))
    (hZ : ∀ z, z ∈ Zn ↔ (∀ σ : Field.absoluteGaloisGroup K,
          2 ^ n • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ = 0) ∧
        π E.galoisRepresentation 1 z ∈ E.tateShafarevich)
    (hK : ∀ z, z ∈ Kn ↔ z ∈ Zn ∧ π E.galoisRepresentation 1 z = 0)
    (hB : ∀ z, z ∈ Bn ↔ ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧
        ∀ σ : Field.absoluteGaloisGroup K,
          ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ =
            E.galoisRepresentation.ρ σ T - T) :
    Bn.relIndex Kn =
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) := by
  obtain ⟨ι, hιinj, hιfix, hιdesc⟩ := exists_iota K E
  refine relIndex_eq_card_of_rel Bn Kn _
    (fun P z ↦ ∃ Q : E.galoisRepresentation, 2 ^ n • Q = ι P ∧
      ∀ σ : Field.absoluteGaloisGroup K,
        ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ =
          E.galoisRepresentation.ρ σ Q - Q) (fun P ↦ ?_) (fun z hz ↦ ?_) ?_
  · -- totality: divide ι P by 2^n and take the coboundary
    obtain ⟨Q, hQ⟩ := div_two_pow K E n (ι P)
    obtain ⟨z, hz⟩ := exists_coboundary K E Q
    have hπ : π E.galoisRepresentation 1 z = 0 := dict_zero_of_principal z Q hz
    refine ⟨z, (hK z).2 ⟨(hZ z).2 ⟨fun σ ↦ ?_, by rw [hπ]; exact zero_mem _⟩, hπ⟩, Q, hQ, hz⟩
    rw [hz σ, smul_sub, ← map_nsmul, hQ, hιfix, sub_self]
  · -- surjectivity: a cycle with trivial class is the coboundary of some Q, and 2^n Q is rational
    obtain ⟨hZz, hπ⟩ := (hK z).1 hz
    have hval := ((hZ z).1 hZz).1
    obtain ⟨Q, hQ⟩ := dict_principal_of_zero z hπ
    have hfix : ∀ σ : Field.absoluteGaloisGroup K,
        E.galoisRepresentation.ρ σ (2 ^ n • Q) = 2 ^ n • Q := by
      intro σ
      have h := hval σ
      rw [hQ σ, smul_sub, ← map_nsmul] at h
      exact sub_eq_zero.mp h
    obtain ⟨P, hP⟩ := hιdesc _ hfix
    exact ⟨P, Q, hP.symm, hQ⟩
  · -- compatibility of the two subgroups
    rintro P P' z z' - - ⟨Q, hQ, hzQ⟩ ⟨Q', hQ', hzQ'⟩
    constructor
    · rintro ⟨S, hS⟩
      have hS' : 2 ^ n • S = P - P' := hS
      refine (hB _).2 ⟨Q - Q' - ι S, ?_, fun σ ↦ ?_⟩
      · rw [smul_sub, smul_sub, hQ, hQ', ← map_nsmul, hS', map_sub, sub_self]
      · rw [c_sub, hzQ σ, hzQ' σ, map_sub, map_sub, hιfix]
        abel
    · intro h
      obtain ⟨T, hT, hzT⟩ := (hB _).1 h
      have hfix : ∀ σ : Field.absoluteGaloisGroup K,
          E.galoisRepresentation.ρ σ (Q - Q' - T) = Q - Q' - T := by
        intro σ
        have e := hzT σ
        rw [c_sub, hzQ σ, hzQ' σ] at e
        rw [map_sub, map_sub, ← sub_eq_zero]
        rw [← sub_eq_zero] at e
        rw [← e]
        abel
      obtain ⟨S, hS⟩ := hιdesc _ hfix
      refine ⟨S, hιinj ?_⟩
      show ι (2 ^ n • S) = ι (P - P')
      rw [map_nsmul, hS, map_sub, ← hQ, ← hQ', smul_sub, smul_sub, hT, sub_zero]

-- DESCENT. The 2^n-descent sequence 0 → E(K)/2^n → Sel_{2^n} → Sha[2^n] → 0, as a count.
theorem reps_card (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (n : ℕ)
    (F : Finset (cocycles E.galoisRepresentation 1))
    (h1 : ∀ z ∈ F, (∀ σ : Field.absoluteGaloisGroup K,
        2 ^ n • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ = 0) ∧
      π E.galoisRepresentation 1 z ∈ E.tateShafarevich)
    (h2 : ∀ z, ((∀ σ : Field.absoluteGaloisGroup K,
        2 ^ n • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ = 0) ∧
      π E.galoisRepresentation 1 z ∈ E.tateShafarevich) → ∃ w ∈ F,
        ∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧ ∀ σ : Field.absoluteGaloisGroup K,
          ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ -
            ((homogeneousCochains E.galoisRepresentation).iCycles 1 w).1 1 σ =
              E.galoisRepresentation.ρ σ T - T)
    (h3 : ∀ z ∈ F, ∀ w ∈ F,
        (∃ T : E.galoisRepresentation, 2 ^ n • T = 0 ∧ ∀ σ : Field.absoluteGaloisGroup K,
          ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ -
            ((homogeneousCochains E.galoisRepresentation).iCycles 1 w).1 1 σ =
              E.galoisRepresentation.ρ σ T - T) → z = w) :
    F.card =
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} := by
  obtain ⟨Zn, Kn, Bn, hZ, hK, hB⟩ := exists_subgroups K E n
  have hKZ : Kn ≤ Zn := fun z hz ↦ ((hK z).1 hz).1
  have hBK : Bn ≤ Kn := by
    intro z hz
    obtain ⟨T, hT, hzT⟩ := (hB z).1 hz
    have hπ : π E.galoisRepresentation 1 z = 0 := dict_zero_of_principal z T hzT
    refine (hK z).2 ⟨(hZ z).2 ⟨fun σ ↦ ?_, by rw [hπ]; exact zero_mem _⟩, hπ⟩
    rw [hzT σ, smul_sub, ← map_nsmul, hT, map_zero, sub_zero]
  have hF : F.card = Bn.relIndex Zn := by
    refine card_reps Bn Zn F (fun z hz ↦ (hZ z).2 (h1 z hz)) (fun z hz ↦ ?_) (fun z hz w hw h ↦ ?_)
    · obtain ⟨w, hw, T, hT, hzw⟩ := h2 z ((hZ z).1 hz)
      exact ⟨w, hw, (hB _).2 ⟨T, hT, fun σ ↦ by rw [c_sub, hzw σ]⟩⟩
    · obtain ⟨T, hT, hzw⟩ := (hB _).1 h
      exact h3 z hz w hw ⟨T, hT, fun σ ↦ by rw [← c_sub, hzw σ]⟩
  rw [hF, ← AddSubgroup.relIndex_mul_relIndex Bn Kn Zn hBK hKZ, relIndex_K_Z K E n Zn Kn hZ hK,
    relIndex_B_K K E n Zn Kn Bn hZ hK hB]

end Glue

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1.H3 := by
  intro h1 h2 h3 K _ _ _ E _
  obtain ⟨L, hL⟩ := h1 K E
  obtain ⟨a, ha, N, hN⟩ := h2 K E L hL
  obtain ⟨M, hM⟩ := h3 K E L a hL ha
  dsimp only at hN hM
  refine ⟨L, a, hL, ha, max N M, fun n hn ↦ ?_⟩
  obtain ⟨F, G, ⟨hF1, hF2, hF3⟩, ⟨hG1, hG2, hG3⟩, hle⟩ := hN n (le_trans (le_max_left _ _) hn)
  obtain ⟨F', G', ⟨hF1', hF2', hF3'⟩, ⟨hG1', hG2', hG3'⟩, hge⟩ :=
    hM n (le_trans (le_max_right _ _) hn)
  have eF := reps_card K E n F hF1 hF2 hF3
  have eG := reps_card K E (n + 1) G hG1 hG2 hG3
  have eF' := reps_card K E n F' hF1' hF2' hF3'
  have eG' := reps_card K E (n + 1) G' hG1' hG2' hG3'
  have hF0 : F.card ≠ 0 := by
    have h0 : ∀ σ : Field.absoluteGaloisGroup K,
        ((homogeneousCochains E.galoisRepresentation).iCycles 1
          (0 : cocycles E.galoisRepresentation 1)).1 1 σ = 0 := fun σ ↦ by
      have h := c_sub (0 : cocycles E.galoisRepresentation 1) 0 σ
      rw [sub_zero, sub_self] at h
      exact h
    obtain ⟨w, hw, -⟩ := hF2 0 ⟨fun σ ↦ by rw [h0 σ, smul_zero], by
      rw [map_zero]; exact zero_mem _⟩
    exact Finset.card_ne_zero.2 ⟨w, hw⟩
  dsimp only
  rw [← eF, ← eG]
  refine ⟨hF0, le_antisymm hle ?_⟩
  rw [eG, ← eG', eF, ← eF']
  exact hge

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R3
