import Mathlib

/-!
# Distributions Supported at a Point of a Variety

Source: https://mathoverflow.net/questions/300968 (freeRmodule, 23 May 2018)
Credit: @sobrien032

Question: “My question is: is this map an isomorphism of vector spaces? If not, under what
conditions on $V$, say, is it an isomorphism?”

`main` states that the specified ordered substitution and evaluation map is a complex-linear
isomorphism for every choice in the question.

Conventions:
* A variety over `ℂ` is an integral separated scheme of finite type over `Spec ℂ`. Finite type
  means locally of finite type and quasi-compact. Smoothness is smoothness of this structure
  morphism, and `a` is any closed point. The ring `R` is the stalk of the structure sheaf at
  `a` with scalars induced by the structure morphism. The canonical evaluation `e : R →ₐ[ℂ] ℂ`
  is expressed by existence. At a closed point the residue field is canonically `ℂ`, so this
  algebra map is unique and its kernel is the maximal ideal.
* `Vec f` consists of the global sections of the sheaf of complex-linear derivations of the
  structure sheaf. These are derivations of sections on every open that commute with restriction.
  The field family also records the uniquely induced derivation on each stalk. On the germ of
  a section the induced map takes the germ of its derivative, independent of the representative
  because restrictions commute with differentiation. `stalkDer` takes this germ operator.
* `Tangent e` is the complex dual of `m / m²` for `m = ker e`. The evaluation of a field in
  this tangent space is the form induced by applying the germ derivation and then `e` on
  `m`. The hypothesis says that this evaluation restricted to `V` is bijective.
* `DistLE m k` consists of complex-linear forms on `R` vanishing on `m^(k+1)`. Their increasing
  supremum `Dist m` is their union over all natural orders `k`. The basis of `V` and the
  commutative polynomial variables are indexed by `Fin n` for any natural number `n).
* An exponent multiset is sorted and applied from the right, so a monomial with exponents
  `u` gives the composition `D₀ ^ u₀ ∘ D₁ ^ u₁ ∘ ⋯` before evaluation. Its degree-zero operator
  is the identity. `orderedMap` extends this action complex-linearly. The linear equivalence
  in the statement is required to agree with this particular map on every polynomial.
* The secondary question about extra conditions on `V` is conditional on a negative answer.
  The affirmative statement settles it without any extra condition. The request for a
  reference or explanation is a request about exposition.
-/

namespace OMA.S_mo_300968

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial

noncomputable section

abbrev complexSpec : Scheme := Spec (CommRingCat.of ℂ)

def constants {X : Scheme} (f : X ⟶ complexSpec) : CommRingCat.of ℂ ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop

abbrev secAlg {X : Scheme} (f : X ⟶ complexSpec) (U : X.Opens) :
    Algebra ℂ Γ(X, U) :=
  (constants f ≫ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom.toAlgebra

abbrev stAlg {X : Scheme} (f : X ⟶ complexSpec) (a : X) :
    Algebra ℂ (X.presheaf.stalk a) :=
  (constants f ≫ X.presheaf.Γgerm a).hom.toAlgebra

abbrev SecDer {X : Scheme} (f : X ⟶ complexSpec) (U : X.Opens) :=
  letI := secAlg f U
  Derivation ℂ Γ(X, U) Γ(X, U)

abbrev StDer {X : Scheme} (f : X ⟶ complexSpec) (a : X) :=
  letI := stAlg f a
  Derivation ℂ (X.presheaf.stalk a) (X.presheaf.stalk a)

abbrev FieldFamily {X : Scheme} (f : X ⟶ complexSpec) :=
  (∀ U : X.Opens, SecDer f U) × (∀ a : X, StDer f a)

/-- Global sheaf derivations, with their induced stalk maps recorded. -/
def Vec {X : Scheme} (f : X ⟶ complexSpec) : Submodule ℂ (FieldFamily f) where
  carrier := {D |
    (∀ (U W : X.Opens) (i : W ⟶ U) (s : Γ(X, U)),
      X.presheaf.map i.op (D.1 U s) = D.1 W (X.presheaf.map i.op s)) ∧
    ∀ (U : X.Opens) (a : X) (ha : a ∈ U) (s : Γ(X, U)),
      X.presheaf.germ U a ha (D.1 U s) = D.2 a (X.presheaf.germ U a ha s)}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro D E hD hE
    constructor
    · intro U W i s
      change X.presheaf.map i.op (D.1 U s + E.1 U s) =
        D.1 W (X.presheaf.map i.op s) + E.1 W (X.presheaf.map i.op s)
      rw [map_add, hD.1, hE.1]
    · intro U a ha s
      change X.presheaf.germ U a ha (D.1 U s + E.1 U s) =
        D.2 a (X.presheaf.germ U a ha s) + E.2 a (X.presheaf.germ U a ha s)
      rw [map_add, hD.2, hE.2]
  smul_mem' := by
    intro c D hD
    constructor
    · intro U W i s
      change X.presheaf.map i.op
          ((constants f ≫ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op) c * D.1 U s) =
        (constants f ≫ X.presheaf.map (homOfLE le_top : W ⟶ ⊤).op) c *
          D.1 W (X.presheaf.map i.op s)
      rw [map_mul, hD.1]
      congr 1
      change ((constants f ≫ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op) ≫
        X.presheaf.map i.op) c = (constants f ≫ X.presheaf.map (homOfLE le_top : W ⟶ ⊤).op) c
      rw [Category.assoc, ← Functor.map_comp]
      rfl
    · intro U a ha s
      change X.presheaf.germ U a ha
          ((constants f ≫ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op) c * D.1 U s) =
        (constants f ≫ X.presheaf.Γgerm a) c *
          D.2 a (X.presheaf.germ U a ha s)
      rw [map_mul, hD.2]
      congr 1
      change ((constants f ≫ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op) ≫
        X.presheaf.germ U a ha) c = (constants f ≫ X.presheaf.Γgerm a) c
      rw [Category.assoc, TopCat.Presheaf.map_germ_eq_Γgerm]

def stalkDer {X : Scheme} (f : X ⟶ complexSpec) (a : X) :
    Vec f →ₗ[ℂ] StDer f a where
  toFun D := D.1.2 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Local

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The tangent space is the complex dual of the cotangent space at the point. -/
abbrev Tangent (e : R →ₐ[ℂ] ℂ) :=
  Module.Dual ℂ (RingHom.ker e.toRingHom).Cotangent

def tangentValue (e : R →ₐ[ℂ] ℂ) :
    Derivation ℂ R R →ₗ[ℂ] Tangent e := by
  let m := RingHom.ker e.toRingHom
  let f (D : Derivation ℂ R R) : m →ₗ[ℂ] ℂ :=
    e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ m.subtype.restrictScalars ℂ
  have h (D : Derivation ℂ R R) : (m • ⊤ : Submodule R m).restrictScalars ℂ ≤
      LinearMap.ker (f D) := by
    intro x hx
    have hx' : (x : R) ∈ m ^ 2 := (m.toCotangent_eq_zero x).mp
      (Submodule.Quotient.mk_eq_zero _ |>.mpr hx)
    change e (D (x : R)) = 0
    generalize (x : R) = y at hx' ⊢
    rw [pow_two] at hx'
    refine Submodule.mul_induction_on hx' ?_ ?_
    · intro a ha b hb
      change e a = 0 at ha
      change e b = 0 at hb
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        ha, hb, zero_mul, zero_mul, add_zero]
    · intro a b ha hb
      rw [map_add, map_add, ha, hb, add_zero]
  let g (D : Derivation ℂ R R) : Tangent e :=
    ((m • ⊤ : Submodule R m).restrictScalars ℂ).liftQ (f D) (h D)
  refine { toFun := g, map_add' := ?_, map_smul' := ?_ }
  · intro D E
    ext x
    obtain ⟨x, rfl⟩ := m.toCotangent_surjective x
    exact map_add e (D x) (E x)
  · intro c D
    ext x
    obtain ⟨x, rfl⟩ := m.toCotangent_surjective x
    exact e.toLinearMap.map_smul c (D x)

/-- Distributions of order at most k, with m equal to the maximal ideal in the application. -/
def DistLE (m : Ideal R) (k : ℕ) : Submodule ℂ (Module.Dual ℂ R) where
  carrier := {φ | ∀ x ∈ m ^ (k + 1), φ x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro φ ψ hφ hψ x hx
    change φ x + ψ x = 0
    rw [hφ x hx, hψ x hx, add_zero]
  smul_mem' := by
    intro c φ hφ x hx
    change c * φ x = 0
    rw [hφ x hx, mul_zero]

/-- The union of all orders, written as the supremum of the increasing submodules. -/
def Dist (m : Ideal R) : Submodule ℂ (Module.Dual ℂ R) := ⨆ k, DistLE m k

def wordOp {ι : Type*} (D : ι → Derivation ℂ R R) :
    List ι → Module.End ℂ R
  | [] => LinearMap.id
  | i :: w => (wordOp D w).comp (D i).toLinearMap

def orderedMap {n : ℕ} (e : R →ₐ[ℂ] ℂ) (D : Fin n → Derivation ℂ R R) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] Module.Dual ℂ R :=
  (Finsupp.lsum ℂ fun u : Fin n →₀ ℕ =>
    (LinearMap.ringLmapEquivSelf ℂ ℂ (Module.Dual ℂ R)).symm
      (e.toLinearMap.comp (wordOp D ((u.toMultiset.sort).reverse)))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

end Local

theorem main : ∀ (X : Scheme) (f : X ⟶ complexSpec)
    [Smooth f] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [IsIntegral X]
    (a : X), IsClosed ({a} : Set X) →
    letI := stAlg f a
    ∃ e : (X.presheaf.stalk a) →ₐ[ℂ] ℂ,
      ∀ (V : Submodule ℂ (Vec f)),
        Function.Bijective ((tangentValue e ∘ₗ stalkDer f a).domRestrict V) →
        ∀ (n : ℕ) (b : Module.Basis (Fin n) ℂ V),
          ∃ F : MvPolynomial (Fin n) ℂ ≃ₗ[ℂ] Dist (IsLocalRing.maximalIdeal (X.presheaf.stalk a)),
            ∀ p, (F p).1 = orderedMap e (fun i => stalkDer f a ((b i).1)) p := by
  sorry

end

end OMA.S_mo_300968
