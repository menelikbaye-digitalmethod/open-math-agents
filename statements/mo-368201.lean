import Mathlib

/-!
# Do products of distance functions separate points?

Source: https://mathoverflow.net/questions/368201
Credit: @Andyi955

Let `(X, d)` be a metric space without isolated points and of diameter `1`, and let
`Y = {y_m}_{m=1}^∞` be a dense subset of `X`. Define `g_0 ≡ 1` and, for `m > 0`,
`g_m(x) = ∏_{j=1}^m d(x, y_j)`. The question asks whether `{g_0, g_1, ...}` separates points
of `X` in the strong linear sense: if `x_1, ..., x_n ∈ X` are pairwise distinct and
`a_1, ..., a_n ∈ ℝ` satisfy `∑_{i=1}^n a_i g_m(x_i) = 0` for every `m ∈ ℕ`, must
`a_1 = ... = a_n = 0`?

## Encoding

* A metric space without isolated points is a `MetricSpace X` satisfying
  `∀ x : X, ¬ IsOpen ({x} : Set X)`.
* Diameter `1` is `Metric.diam (Set.univ : Set X) = 1`.
* A dense countable subset `Y = {y_m}` is modeled as an injective sequence `y : ℕ → X`
  with `DenseRange y` (injectivity ensures `y` enumerates distinct points of `Y`).
* `distProd y m x` is `∏ j ∈ Finset.range m, dist x (y j)`, so `distProd y 0 x = 1`
  and `distProd y (m + 1) x = distProd y m x * dist x (y m)`.
* Distinct points `x_1, ..., x_n ∈ X` are modeled by `x : Fin n → X` with `Function.Injective x`.
-/

namespace OMA.S_mo_368201

/-- The `m`-th product of distance functions `g_m(x) = ∏_{j < m} dist x (y j)` (with `g_0 ≡ 1`). -/
def distProd {X : Type} [MetricSpace X] (y : ℕ → X) (m : ℕ) (x : X) : ℝ :=
  ∏ j ∈ Finset.range m, dist x (y j)

/-- **MathOverflow #368201**: For every metric space `(X, d)` without isolated points and of
diameter `1`, every injective dense sequence `y : ℕ → X`, every finite family of pairwise distinct
points `x : Fin n → X`, and every `a : Fin n → ℝ`, if `∑ i, a i * distProd y m (x i) = 0` for all
`m : ℕ`, then `a i = 0` for all `i : Fin n`. -/
theorem main :
    ∀ (X : Type) [MetricSpace X],
      (∀ x : X, ¬ IsOpen ({x} : Set X)) →
      Metric.diam (Set.univ : Set X) = 1 →
      ∀ (y : ℕ → X), Function.Injective y → DenseRange y →
      ∀ (n : ℕ) (x : Fin n → X) (a : Fin n → ℝ),
        Function.Injective x →
        (∀ m : ℕ, ∑ i : Fin n, a i * distProd y m (x i) = 0) →
        ∀ i : Fin n, a i = 0 := by
  sorry

end OMA.S_mo_368201
