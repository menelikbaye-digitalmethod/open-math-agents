import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-!
# Kissing numbers with distance d: phase transition at sqrt 2

Source: https://mathoverflow.net/questions/326903

Let `A_d(n)` be the maximum number of points that can be packed on the unit sphere in `ℝ^n` such
that any two distinct points are at Euclidean distance at least `d`.

The source asks how `A_d(n)` grows with dimension `n` for `d ∈ (1, √2)` and `d ∈ (√2, √3)`:
in particular, whether `A_d(n)` is always either exponential, linear, or constant in `n`, and
whether the exact phase transition between exponential and sub-exponential growth occurs at
`d = √2`.

We formalize the complete three-regime trichotomy at `d = √2`:
1. For every `0 < d < √2`, `A_d(n)` grows exponentially in `n` (`∃ c > 1, ∀ n ≥ 1, A_d(n) ≥ c^n`).
2. At `d = √2`, `A_{√2}(n) = 2 * n` for every `n`.
3. For every `d > √2`, `A_d(n)` is bounded by a constant `C` independent of `n`.
-/

namespace OMA.S_mo_326903

/-- A finite set `S` of unit vectors in `EuclideanSpace ℝ (Fin n)` is a `d`-separated spherical
packing if every two distinct points of `S` are at distance at least `d`. -/
def IsSphericalPacking (n : ℕ) (d : ℝ) (S : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x ∈ S, ‖x‖ = 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ ‖x - y‖)

/-- The spherical packing number `A_d(n)` undergoes an exact phase transition at `d = √2`:
exponential growth for `0 < d < √2`, exact linear value `2 * n` at `d = √2`, and a uniform
dimension-independent constant upper bound for `d > √2`. -/
theorem main :
    (∀ d : ℝ, 0 < d → d < Real.sqrt 2 →
      ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n →
        ∃ S : Finset (EuclideanSpace ℝ (Fin n)),
          IsSphericalPacking n d S ∧ c ^ n ≤ (S.card : ℝ)) ∧
    (∀ n : ℕ,
      (∃ S : Finset (EuclideanSpace ℝ (Fin n)),
        IsSphericalPacking n (Real.sqrt 2) S ∧ S.card = 2 * n) ∧
      (∀ S : Finset (EuclideanSpace ℝ (Fin n)),
        IsSphericalPacking n (Real.sqrt 2) S → S.card ≤ 2 * n)) ∧
    (∀ d : ℝ, Real.sqrt 2 < d →
      ∃ C : ℝ, ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
        IsSphericalPacking n d S → (S.card : ℝ) ≤ C) := by
  sorry

end OMA.S_mo_326903
