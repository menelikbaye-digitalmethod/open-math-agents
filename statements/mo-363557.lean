import Mathlib

/-!
# Composing equal-characteristic and mixed-characteristic deformations

Source: https://mathoverflow.net/questions/363557
Credit: @futurum-dev

Over an algebraically closed field k of characteristic p, suppose a k-point of a
moduli space deforms both to a k[[t]]-point B and to a Witt-vector point C.
Must there be a W(k)[[t]]-point whose reductions modulo p and t are B and C?
The answer is negative. Even for a scheme, two points with the same special
fiber need not come from one simultaneous deformation.
-/

namespace OMA.S_mo_363557

open AlgebraicGeometry CategoryTheory

universe u

abbrev point (R : Type u) [CommRing R] (M : Scheme.{u}) :=
  Spec (CommRingCat.of R) ⟶ M

noncomputable abbrev specialize {R S : Type u} [CommRing R] [CommRing S] {M : Scheme.{u}}
    (f : R →+* S) (x : point R M) : point S M :=
  Spec.map (CommRingCat.ofHom f) ≫ x

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [IsAlgClosed k],
    ¬ ∀ (M : Scheme.{u}) (B : point (PowerSeries k) M) (C : point (WittVector p k) M),
      specialize PowerSeries.constantCoeff B = specialize WittVector.constantCoeff C →
      ∃ D : point (PowerSeries (WittVector p k)) M,
        specialize (PowerSeries.map WittVector.constantCoeff) D = B ∧
        specialize PowerSeries.constantCoeff D = C := by
  sorry

end OMA.S_mo_363557
