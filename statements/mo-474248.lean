import Mathlib
/-! # Increase of self-intersection of the canonical divisor on complex smooth projective surfaces
https://mathoverflow.net/questions/474248

Numerical divisor formulation on the resolution: `I` is intersection, `K` the canonical class,
and `E` the contracted curves. The Mumford pullback of the pushed-forward canonical divisor is
the unique lift differing from `K` by an exceptional combination and meeting each `E i` in zero.
The square downstairs is by definition the square of this numerical pullback.
-/
namespace OMA.S_mo_474248
open scoped BigOperators Matrix

theorem main : ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ}, 0 < n →
    ∀ (I : V →ₗ[ℚ] V →ₗ[ℚ] ℚ), (∀ x y, I x y = I y x) →
    ∀ (K : V) (E : Fin n → V),
    let M : Matrix (Fin n) (Fin n) ℚ := fun i j => I (E i) (E j)
    let b := fun i => I (E i) K
    (∀ x : Fin n → ℚ, x ≠ 0 → dotProduct x (M.mulVec x) < 0) →
    ∃! a : Fin n → ℚ,
      (∀ i, I (E i) (K - ∑ j, a j • E j) = 0) ∧
      I (K - ∑ j, a j • E j) (K - ∑ j, a j • E j) - I K K =
        - dotProduct b (M⁻¹.mulVec b) := by sorry
end OMA.S_mo_474248
