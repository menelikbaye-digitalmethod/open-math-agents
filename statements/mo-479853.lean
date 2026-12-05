import Mathlib
/-! # Irreducible non-reductive subgroup in GL(n) over a characteristic 0 field
https://mathoverflow.net/questions/479853

Geometric-point formulation of the representation-theoretic core. Unipotent linear groups are described by simultaneous unitriangularity, equivalently a filtration on which they act trivially on graded pieces. Every normal such subgroup of an irreducible linear group is trivial; in particular this rules out its unipotent radical. -/
namespace OMA.S_mo_479853

theorem main : ∀ (k : Type*) [Field k] [CharZero k] (V : Type*) [AddCommGroup V]
    [Module (AlgebraicClosure k) V] [FiniteDimensional (AlgebraicClosure k) V]
    (H : Subgroup (V ≃ₗ[AlgebraicClosure k] V))
    (irr : ∀ W : Submodule (AlgebraicClosure k) V,
      (∀ h : H, ∀ v ∈ W, h.val v ∈ W) → W = ⊥ ∨ W = ⊤)
    (U : Subgroup H) [U.Normal]
    (unip : ∃ (m : ℕ) (F : ℕ → Submodule (AlgebraicClosure k) V),
      F 0 = ⊥ ∧ F m = ⊤ ∧ Monotone F ∧
      ∀ i < m, ∀ u : U, ∀ v ∈ F (i+1),
        u.val.val v - v ∈ F i), U = ⊥ := by sorry
end OMA.S_mo_479853
