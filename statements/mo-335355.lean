import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.Algebra.DualNumber

/-!
# Lie algebra of an elliptic curve

Source: https://mathoverflow.net/questions/335355

In Lauter–Viray, arXiv:1206.6942, §3.2, the group is the elliptic curve after
base change to $A/\mu$ or $A/\mu^n$. Its Lie algebra is the relative tangent
space at the origin. We use projective points on a Weierstrass model. A tangent
vector is a point over the dual numbers whose reduction is the origin
$[0:1:0]$. These points have a unique representative $[a\varepsilon:1:0]$.

A curve endomorphism induces maps on both the base-ring and dual-number points.
The maps fix the origin and commute with reduction and with
$\varepsilon\mapsto r\varepsilon$. The claim identifies the action of any
such endomorphism on the tangent space with a unique scalar. The arithmetic
data of §3.2 specify an existing subset $S_n$, the action of $\phi$ for an
element of $S_n$, the action of its normalized residual endomorphism
$\widetilde\phi$, and the two scalars $\delta,\widetilde\delta$. For these
data the theorem spells out the defining conditions of $S_n^{\mathrm{Lie}}$
at both levels as tests on the tangent vector $[\varepsilon:1:0]$.
-/

namespace OMA.S_mo_335355

open TrivSqZeroExt
open scoped DualNumber WeierstrassCurve.Projective

universe u v

/-- A projective solution with a unimodular triple of coordinates. Over the local
rings in the question this is exactly a point on the projective curve. -/
def CurvePoint {R : Type u} [CommRing R] (W : WeierstrassCurve R) :=
  { q : WeierstrassCurve.Projective.PointClass R //
    ∃ p : Fin 3 → R, ⟦p⟧ = q ∧ W.toProjective.Equation p ∧
      ∃ a b c : R, a * p 0 + b * p 1 + c * p 2 = 1 }

/-- Apply a ring homomorphism to a class of homogeneous coordinates. -/
def mapPointClass {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    WeierstrassCurve.Projective.PointClass R → WeierstrassCurve.Projective.PointClass S :=
  Quotient.map (fun P => f ∘ P) (by
    intro P Q h
    obtain ⟨a, rfl⟩ := h
    exact ⟨Units.map f.toMonoidHom a, by
      change (f (a : R)) • (f ∘ Q) = f ∘ ((a : R) • Q)
      exact (WeierstrassCurve.Projective.comp_smul f Q a).symm⟩)

/-- Base change of projective coordinates along a ring homomorphism. -/
def mapPoint {R S : Type u} [CommRing R] [CommRing S] {W : WeierstrassCurve R}
    {W' : WeierstrassCurve S} (f : R →+* S) (hW : W.map f = W')
    (p : CurvePoint W) : CurvePoint W' := by
  refine ⟨mapPointClass f p.val, ?_⟩
  obtain ⟨P, hP, hEq, a, b, c, h⟩ := p.property
  refine ⟨f ∘ P, congrArg (mapPointClass f) hP, hW ▸ hEq.map f, f a, f b, f c, ?_⟩
  simpa only [Function.comp_apply, map_add, map_mul, map_one] using congrArg f h

/-- The group identity in projective coordinates. -/
def origin {R : Type u} [CommRing R] (W : WeierstrassCurve R) : CurvePoint W :=
  ⟨⟦![0, 1, 0]⟧, ![0, 1, 0], rfl, WeierstrassCurve.Projective.equation_zero, 0, 1, 0, by simp⟩

/-- The curve over the dual numbers of the base. -/
abbrev dualCurve {R : Type u} [CommRing R] (W : WeierstrassCurve R) :=
  W.map (algebraMap R R[ε])

/-- Reduction along the augmentation of the dual numbers. -/
def reducePoint {R : Type u} [CommRing R] (W : WeierstrassCurve R) :
    CurvePoint (dualCurve W) → CurvePoint W :=
  mapPoint (fstHom R R R).toRingHom (by ext <;> rfl)

/-- Base change along the map of dual numbers sending ε to r ε. -/
def scalePoint {R : Type u} [CommRing R] (W : WeierstrassCurve R) (r : R) :
    CurvePoint (dualCurve W) → CurvePoint (dualCurve W) :=
  mapPoint (TrivSqZeroExt.map (r • (LinearMap.id : R →ₗ[R] R))).toRingHom
    (by
      ext <;> simp [dualCurve, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.map_inl])

/-- The relative tangent space at the origin, presented by dual-number points. -/
def Lie {R : Type u} [CommRing R] (W : WeierstrassCurve R) :=
  { p : CurvePoint (dualCurve W) // reducePoint W p = origin W }

/-- The tangent vector with parameter a in the chart Y = 1. -/
def tangentVector {R : Type u} [CommRing R] (W : WeierstrassCurve R) (a : R) : Lie W := by
  let P : Fin 3 → R[ε] := ![inr a, 1, 0]
  have hEq : (dualCurve W).toProjective.Equation P := by
    apply (WeierstrassCurve.Projective.equation_of_Z_eq_zero (P := P) rfl).mpr
    change (inr a : R[ε]) ^ 3 = 0
    simp [pow_succ]
  refine ⟨⟨⟦P⟧, P, rfl, hEq, 0, 1, 0, by simp [P]⟩, Subtype.ext ?_⟩
  let f := (fstHom R R R).toRingHom
  change (⟦f ∘ ![inr a, 1, 0]⟧ : WeierstrassCurve.Projective.PointClass R) =
    ⟦![0, 1, 0]⟧
  rw [WeierstrassCurve.Projective.comp_fin3, map_one, map_zero]
  rfl

/-- The two evaluations of an origin-preserving curve endomorphism and their
naturality under the augmentation and the scaling maps of the dual numbers. -/
structure PointedAction {R : Type u} [CommRing R] (W : WeierstrassCurve R) where
  onBase : CurvePoint W → CurvePoint W
  onDual : CurvePoint (dualCurve W) → CurvePoint (dualCurve W)
  fixesOrigin : onBase (origin W) = origin W
  commutesReduction : ∀ p, reducePoint W (onDual p) = onBase (reducePoint W p)
  commutesScaling : ∀ (r : R) p, onDual (scalePoint W r p) = scalePoint W r (onDual p)

/-- The induced endomorphism of the tangent space. -/
def PointedAction.onLie {R : Type u} [CommRing R] {W : WeierstrassCurve R}
    (f : PointedAction W) (p : Lie W) : Lie W :=
  ⟨f.onDual p.val, (f.commutesReduction p.val).trans ((congrArg f.onBase p.property).trans f.fixesOrigin)⟩

/-- The meaning of the paper's equality of an endomorphism and a scalar in Lie(E).
The equality is equality of their actions on every tangent vector. -/
def ActsByScalar {R : Type u} [CommRing R] {W : WeierstrassCurve R}
    (f : PointedAction W) (r : R) : Prop :=
  ∀ p : Lie W, (f.onLie p).val = scalePoint W r p.val

/-- The two Lie tests imposed on the given set Sₙ in §3.2. -/
def lieSubset {R₁ Rₙ : Type u} [CommRing R₁] [CommRing Rₙ]
    {E₁ : WeierstrassCurve R₁} {Eₙ : WeierstrassCurve Rₙ}
    {Endₙ : Type v} (Sₙ : Set Endₙ) (action : Sₙ → PointedAction Eₙ)
    (normalized : Sₙ → PointedAction E₁) (δ : Rₙ) (deltaTilde : R₁) : Set Endₙ :=
  { φ | ∃ h : φ ∈ Sₙ, ActsByScalar (normalized ⟨φ, h⟩) deltaTilde ∧
      ActsByScalar (action ⟨φ, h⟩) δ }

/-- All tangent vectors have a unique coordinate and every induced action is
multiplication by a unique base scalar. In the two reductions of the paper
one can read both equalities from the image of the coordinate-one vector. -/
theorem main :
    (∀ (R : Type u) [CommRing R] (W : WeierstrassCurve R),
      Function.Bijective (tangentVector W) ∧
      ∀ f : PointedAction W, ∃! r : R, ActsByScalar f r) ∧
    ∀ (A : Type u) [CommRing A] (μ : Ideal A) [μ.IsMaximal] (n : ℕ) (_ : 0 < n)
      (E : WeierstrassCurve A) [E.IsElliptic],
      let E₁ := E.map (Ideal.Quotient.mk μ)
      let Eₙ := E.map (Ideal.Quotient.mk (μ ^ n))
      ∀ (Endₙ : Type v) (Sₙ : Set Endₙ) (action : Sₙ → PointedAction Eₙ)
        (normalized : Sₙ → PointedAction E₁) (δ deltaTilde : A),
        lieSubset Sₙ action normalized (Ideal.Quotient.mk (μ ^ n) δ)
            (Ideal.Quotient.mk μ deltaTilde) =
          { φ | ∃ h : φ ∈ Sₙ,
              (normalized ⟨φ, h⟩).onLie (tangentVector E₁ 1) =
                tangentVector E₁ (Ideal.Quotient.mk μ deltaTilde) ∧
              (action ⟨φ, h⟩).onLie (tangentVector Eₙ 1) =
                tangentVector Eₙ (Ideal.Quotient.mk (μ ^ n) δ) } := by
  sorry

end OMA.S_mo_335355
