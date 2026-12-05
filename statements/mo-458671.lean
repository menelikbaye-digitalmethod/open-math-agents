import Mathlib

/-!
# Is every finite metric space representable in a pseudo-Euclidean space?

Source: https://mathoverflow.net/questions/458671
Credit: @GarnetCullet

The source asks: given a finite metric space `(X, d)` with `|X| = n`, are there `n` points of
`ℝⁿ`, with a (flat) pseudo-Riemannian metric of signature `(n - k, k, 0)` for some `k`, whose
matrix of distances is the same as that of `X`?

Choices made here:

* A pseudo-Riemannian metric of signature `(n - k, k, 0)` on `ℝⁿ` (constant, as in the source's
  multidimensional-scaling setting) is a nondegenerate quadratic form with `n - k` positive and
  `k` negative squares. Up to a linear change of coordinates it is the diagonal form
  `Q(v) = ∑ₗ sₗ vₗ²` with every `sₗ ∈ {1, -1}`; `k` is the number of `l` with `sₗ = -1`. The
  form is given here by such a sign vector `s`, which also covers every `k` from `0` to `n`.
* In a pseudo-Euclidean space the squared "distance" between `u` and `v` is `Q(u - v)`, which
  may be negative. "The same matrix of distances" is read as `Q(y a - y b) = d(a, b)²` for all
  `a, b ∈ X`.
* The `n` points are required to be distinct (`y` injective), matching "a set `Y` of `n`
  points".
* `ℝⁿ` is `Fin n → ℝ` with `n = Fintype.card X`.
-/

namespace OMA.S_mo_458671

theorem main :
    ∀ (X : Type) [Fintype X] [MetricSpace X],
      ∃ s : Fin (Fintype.card X) → ℝ, (∀ l, s l = 1 ∨ s l = -1) ∧
        ∃ y : X → Fin (Fintype.card X) → ℝ, Function.Injective y ∧
          ∀ a b : X, ∑ l, s l * (y a l - y b l) ^ 2 = dist a b ^ 2 := by
  sorry

end OMA.S_mo_458671
