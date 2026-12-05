import Mathlib

/-!
# Isolatedness of the critical points of the potential of planar point sources

Source: https://mathoverflow.net/questions/232728
Credit: @max-otc

Let `α > 1` be a real constant and `n ≥ 2` an integer. Let `p_1, ..., p_n` be distinct points of
`ℝ²` and `q_1, ..., q_n` positive reals. Define, on `ℝ² \ {p_1, ..., p_n}`,
`F(x) = ∑ i, (q_i / ‖x - p_i‖ ^ α) • (x - p_i)`, and let `U` be the potential function of `F`.
The question asks:

  Is it true that every critical point of `U` is isolated, or even better, non-degenerate?

`main` states that every critical point of `U` is isolated.

How the question is encoded:
* `ℝ²` is `EuclideanSpace ℝ (Fin 2)`, so `‖·‖` is the Euclidean norm.
* A critical point of the potential `U` is a point, different from every `p_i`, at which `F`
  vanishes. This does not depend on the sign convention relating `U` to `F`.
  The condition `x ≠ p_i` is explicit because Lean's `F` is also defined at the points `p_i`.
* `c` is isolated if no point in some punctured neighbourhood of `c` is a critical point.
* `α` is any real number greater than `1`, and `‖x - p_i‖ ^ α` is the real power.

Left out: the stronger "non-degenerate" alternative (the Hessian of `U` is nonsingular at every
critical point). As asked for all `α > 1`, it fails at `α = 2`: for unit weights at the cube roots
of unity, the complex conjugate of `F` is `3 z² / (z³ - 1)`, which has a double zero at `0`.
This example does not decide non-degeneracy for any `α ≠ 2`.

An answer in the source gives an argument that critical points are isolated when `α = 2`, and says
that the other cases remain open. `main` includes `α = 2`, as the question does.
-/

namespace OMA.S_mo_232728

open scoped Topology

/-- `x` is a critical point of the potential: it is none of the sources `p i`, and the field
`F(x) = ∑ i, (q i / ‖x - p i‖ ^ α) • (x - p i)` vanishes at `x`. -/
def IsCriticalPoint {n : ℕ} (α : ℝ) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (q : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i, x ≠ p i) ∧ ∑ i, (q i / ‖x - p i‖ ^ α) • (x - p i) = 0

/-- Every critical point of the potential is isolated. -/
theorem main : ∀ α : ℝ, 1 < α → ∀ n : ℕ, 2 ≤ n →
    ∀ p : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective p →
    ∀ q : Fin n → ℝ, (∀ i, 0 < q i) →
    ∀ c : EuclideanSpace ℝ (Fin 2), IsCriticalPoint α p q c →
      ∀ᶠ x in 𝓝[≠] c, ¬ IsCriticalPoint α p q x := by
  sorry

end OMA.S_mo_232728
