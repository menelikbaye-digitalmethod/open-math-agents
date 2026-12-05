import Mathlib

/-!
# Invariant compact subsets of a discretely valued division ring

Source: https://mathoverflow.net/questions/319023

The question asks for a finite disjoint cover of a compact conjugation-invariant
subset of the valuation ring by balls of a common depth, centered in the subset
and individually invariant under conjugation by units of the valuation ring.

Formalization notes

* The valuation is normalized and multiplicatively written in `ℤᵐ⁰`. The
  additive condition that the valuation of a difference is at least `e`
  becomes the multiplicative inequality at `WithZero.exp (-(e : ℤ))`.
* `Valued` supplies the valuation topology. Compactness for the subset uses
  the induced topology on the valuation ring.
* The centers form a finite subset of the compact set. Disjointness is for
  distinct centers. The depth is positive, so the ball radius is strictly
  smaller than the unit radius.
-/

namespace OMA.S_mo_319023

open scoped WithZero

abbrev Integers (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] : Subring K :=
  (Valued.v : Valuation K ℤᵐ⁰).integer

def unitConjugate {R : Type*} [Ring R] (u : Rˣ) (x : R) : R :=
  (u : R) * x * (↑u⁻¹ : R)

def depthBall {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (e : ℕ) (b : Integers K) : Set (Integers K) :=
  {x | (Valued.v : Valuation K ℤᵐ⁰) ((b : K) - (x : K)) ≤ WithZero.exp (-(e : ℤ))}

theorem main : ∀ {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰] [CompleteSpace K],
    Function.Surjective (Valued.v : Valuation K ℤᵐ⁰) →
    ∀ (F : Set (Integers K)), IsCompact F →
      (∀ x ∈ F, ∀ u : (Integers K)ˣ, unitConjugate u x ∈ F) →
      ∃ (e : ℕ) (centers : Finset (Integers K)), 0 < e ∧
        (∀ b ∈ centers, b ∈ F) ∧
        (∀ b ∈ centers, ∀ c ∈ centers, b ≠ c → Disjoint (depthBall e b) (depthBall e c)) ∧
        (∀ x ∈ F, ∃ b ∈ centers, x ∈ depthBall e b) ∧
        ∀ b ∈ centers, ∀ (u : (Integers K)ˣ) (x : Integers K),
          x ∈ depthBall e b → unitConjugate u x ∈ depthBall e b := by
  sorry

end OMA.S_mo_319023
