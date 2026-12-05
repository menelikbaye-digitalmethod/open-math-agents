import Mathlib

/-!
# Dispersion points of Lipschitz functions

Source: https://mathoverflow.net/questions/473112
Credit: Nate River

For a function `f : ℝ^n → ℝ^m` with `m < n`, a point `x ∈ ℝ^n` is called a dispersion point of `f`
if `liminf_{y → x} ‖f y - f x‖ / ‖y - x‖ > 0`. The question asks for the supremal Hausdorff
dimension of the set of dispersion points of a Lipschitz function `f : ℝ^n → ℝ^m`, noting the
example `x ↦ ‖x‖` having a dispersion point at the origin.

What is formalized:
1. For `m = 1` and `n ≥ 2`, the set of dispersion points of every Lipschitz function
   `f : ℝ^n → ℝ^1` is countable (and hence has Hausdorff dimension `0`), and there exists a
   Lipschitz function with a nonempty set of dispersion points (so the supremal Hausdorff
   dimension is `0`).
2. For all `1 ≤ m < n`, the set of dispersion points of every Lipschitz function `f : ℝ^n → ℝ^m`
   has Hausdorff dimension at most `m`, and there exists a Lipschitz function `f : ℝ^n → ℝ^m`
   whose set of dispersion points is nonempty and has Hausdorff dimension `m - 1` (generalizing the
   norm example via `x ↦ (x₁, ..., x_{m-1}, ‖(x_m, ..., x_n)‖)`).

Note: Whether the supremal Hausdorff dimension for `m ≥ 2` is `m - 1`, `m`, or intermediate is not
asserted here; `main` captures the settled `0` answer for `m = 1` and the `[m - 1, m]` bounds for
general `1 ≤ m < n`.

Conventions:
* `ℝ^n` is `EuclideanSpace ℝ (Fin n)`.
* `dispersionPoints f` uses `Filter.liminf` along `𝓝[≠] x` in `ℝ`. For any Lipschitz `f`, the
  difference quotient `‖f y - f x‖ / ‖y - x‖` is bounded between `0` and the Lipschitz constant,
  so `Filter.liminf` is the genuine real liminf with no junk values.
* Hausdorff dimension is Mathlib's `dimH` (valued in `ℝ≥0∞`).
-/

namespace OMA.S_mo_473112

open Filter
open scoped Topology

/-- The set of dispersion points of `f : ℝ^n → ℝ^m`: points `x` where
`liminf_{y → x, y ≠ x} ‖f y - f x‖ / ‖y - x‖ > 0`. -/
noncomputable def dispersionPoints {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < Filter.liminf (fun y => ‖f y - f x‖ / ‖y - x‖) (𝓝[≠] x)}

/-- Settled bounds for the Hausdorff dimension of dispersion points of Lipschitz maps `ℝ^n → ℝ^m`
(`1 ≤ m < n`): countable (dimension `0`) when `m = 1`, dimension at most `m` in general, and an
explicit Lipschitz map achieving dimension `m - 1` with nonempty dispersion set. -/
theorem main :
    (∀ (n : ℕ), 2 ≤ n → ∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1)),
      (∃ K : NNReal, LipschitzWith K f) →
      (dispersionPoints f).Countable ∧ dimH (dispersionPoints f) = 0) ∧
    (∀ (m n : ℕ), 1 ≤ m → m < n →
      (∀ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
        (∃ K : NNReal, LipschitzWith K f) →
        dimH (dispersionPoints f) ≤ (m : ENNReal)) ∧
      (∃ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (K : NNReal),
        LipschitzWith K f ∧ (dispersionPoints f).Nonempty ∧
        dimH (dispersionPoints f) = ((m - 1 : ℕ) : ENNReal))) := by
  sorry

end OMA.S_mo_473112
