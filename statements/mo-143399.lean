import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basic

/-!
# Hermitian forms over quaternion algebra

Source: https://mathoverflow.net/questions/143399
Credit: @yhay81

The question takes a quaternion algebra `Q = (a, b)` (`i² = a`, `j² = b`, `ij = -ji`) over a
field `k` of characteristic `≠ 2`, and `K = k(t)(α)` with `α = √(at² + b)`, and states "Now `Q`
splits over `K`", that is, `Q ⊗ K ≅ M₂(K)`. (The explicit splitting written in the question,
`i ↦ diag(α, -α)`, `j ↦ [[0, b], [1, 0]]`, is not a homomorphism, as the first comment points
out; it is not used here.)

Stated here: that splitting. `Q ⊗ K` is the quaternion algebra over `K` with the same `a, b`,
so the claim is stated for any field `K` of characteristic `≠ 2` with nonzero `a, b ∈ K` and
elements `t, α ∈ K` with `α² = at² + b` (as in `K = k(t)(√(at² + b))`): the quaternion algebra
`(a, b)` over `K` (Mathlib's `QuaternionAlgebra K a 0 b`, with `i² = a`, `j² = b`,
`ji = -ij`) is isomorphic as a `K`-algebra to the `2 × 2` matrices over `K`.

Not stated here: the two questions asked (a splitting compatible with the involution
`σ = Int(i) ∘ τ`, and the correspondence of hermitian and skew-hermitian forms).
-/

namespace OMA.S_mo_143399

/-- `(a, b)` splits over any field containing `t, α` with `α² = at² + b`. -/
theorem main :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ a b t α : K, a ≠ 0 → b ≠ 0 →
      α ^ 2 = a * t ^ 2 + b →
        Nonempty (QuaternionAlgebra K a 0 b ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  sorry

end OMA.S_mo_143399
