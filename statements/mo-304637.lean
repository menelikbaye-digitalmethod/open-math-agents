import Mathlib

/-!
# Composing great-circle rotations on the sphere over a finite field

Source: https://mathoverflow.net/questions/304637
Credit: @t1c1

On the sphere `v ⬝ᵥ v = 1` over `F_q` the asker assigns to two points `x`, `y` the rotation in
`SO_3(F_q)` along the circle connecting them, and guesses that the composite `x ↦ y ↦ z` equals
the direct rotation `x ↦ z` precisely for the `y` lying on the circle through `x` and `z`.
`main` states this guess for every finite field of odd characteristic.
Conventions: the rotation from `x` to `y` is a matrix `g` with `gᵀ * g = 1`, `det g = 1`,
`g x = y` that fixes the axis `crossProduct x y`; a pair is suitable when `(x ⬝ᵥ y) ^ 2 ≠ 1`
(the plane through `0`, `x`, `y` is nondegenerate); the circle through `x` and `z` is the
sphere cut with the plane spanned by `x` and `z`.
-/

namespace OMA.S_mo_304637

open Matrix

/-- `g` is the rotation of the sphere along the great circle from `x` to `y`: an element of
`SO_3(K)` (`gᵀ * g = 1` and `det g = 1`) with `g x = y` that fixes the axis `crossProduct x y`
of the plane through `0`, `x` and `y`. -/
def IsCircleRotation {K : Type*} [Field K] (x y : Fin 3 → K)
    (g : Matrix (Fin 3) (Fin 3) K) : Prop :=
  gᵀ * g = 1 ∧ g.det = 1 ∧ g *ᵥ x = y ∧ g *ᵥ crossProduct x y = crossProduct x y

theorem main : ∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 →
    ∀ (x y z : Fin 3 → K), x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → z ⬝ᵥ z = 1 →
    (x ⬝ᵥ y) ^ 2 ≠ 1 → (y ⬝ᵥ z) ^ 2 ≠ 1 → (x ⬝ᵥ z) ^ 2 ≠ 1 →
    ∀ (A B C : Matrix (Fin 3) (Fin 3) K), IsCircleRotation x y A →
      IsCircleRotation y z B → IsCircleRotation x z C →
      (B * A = C ↔ y ∈ Submodule.span K {x, z}) := by
  sorry

end OMA.S_mo_304637
