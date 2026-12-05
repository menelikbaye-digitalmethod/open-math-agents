import Mathlib

/-!
# Invertibility from finite-dimensional local units and their adjoints

Christian Herrmann, *Direct finiteness of representable regular rings with involution*,
Section 0 (Erratum), the sufficient condition (∗) for a unit.
https://arxiv.org/abs/1901.03555

Let a regular star-ring act faithfully on a pre-hermitean space, with star acting by adjoints.
An element is a unit if on each finite-dimensional subspace it and its adjoint agree
with a linear automorphism and its adjoint on a finite-dimensional enlargement.
We use the left-module convention for scalars, equivalently a right module over the opposite ring.
-/

namespace OMA.S_arxiv_1901_03555

structure Form (F V : Type*) [DivisionRing F] [StarRing F] [AddCommGroup V] [Module F V] where
  pair : V → V → F
  add_left : ∀ x y z, pair (x + y) z = pair x z + pair y z
  add_right : ∀ x y z, pair x (y + z) = pair x y + pair x z
  smul_left : ∀ (c : F) x y, pair (c • x) y = pair x y * star c
  smul_right : ∀ (c : F) x y, pair x (c • y) = c * pair x y
  orthosym : ∀ x y, pair x y = 0 ↔ pair y x = 0
  nondegenerate : ∀ y, (∀ x, pair x y = 0) → y = 0

def LocallyInvertible {F R V : Type*} [DivisionRing F] [StarRing F]
    [Ring R] [StarRing R] [AddCommGroup V] [Module F V]
    (B : Form F V) (ρ : R →+* Module.End F V) (r : R) : Prop :=
  ∀ (U : Submodule F V), Module.Finite F U →
    ∃ (W : Submodule F V) (hUW : U ≤ W), Module.Finite F W ∧
      ∃ (α : W ≃ₗ[F] W) (αadj : W →ₗ[F] W),
        (∀ u v : W, B.pair (α u : V) (v : V) = B.pair (u : V) (αadj v : V)) ∧
        ∀ v : U, (α ⟨v, hUW v.property⟩ : V) = ρ r v ∧
          (αadj ⟨v, hUW v.property⟩ : V) = ρ (star r) v

theorem main :
    ∀ (F R V : Type*) [DivisionRing F] [StarRing F] [Ring R] [StarRing R]
      [AddCommGroup V] [Module F V] (B : Form F V) (ρ : R →+* Module.End F V),
      Function.Injective ρ →
      (∀ r : R, ∃ s, r * s * r = r) →
      (∀ r : R, r * star r = 0 → r = 0) →
      (∀ (r : R) (x y : V), B.pair (ρ r x) y = B.pair x (ρ (star r) y)) →
      ∀ r : R, LocallyInvertible B ρ r → IsUnit r := by
  sorry

end OMA.S_arxiv_1901_03555
