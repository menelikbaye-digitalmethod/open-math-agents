import Mathlib

/-! # Base change for the canonical derivation map
Source: https://mathoverflow.net/questions/262946

The two scalar towers encode a commutative square. A base-changed derivation
would in particular give a function satisfying the compatibility below, with
the tensor factors written in symmetric order (scalars first).
-/
namespace OMA.S_mo_262946
open scoped TensorProduct

theorem main : ∀ (A B A' B' : Type) [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra A B] [Algebra A A'] [Algebra B B'] [Algebra A' B'] [Algebra A B']
    [IsScalarTower A B B'] [IsScalarTower A A' B'],
    ∃ d : B' → B' ⊗[B] Ω[B⁄A], ∀ b : B,
      d (algebraMap B B' b) = (1 : B') ⊗ₜ[B] (KaehlerDifferential.D A B b) := by sorry
end OMA.S_mo_262946
