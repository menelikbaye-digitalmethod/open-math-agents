import Mathlib

/-!
# Purely non-algebraic extension that is not separable

Source: https://mathoverflow.net/questions/131903

Can you give an example of a field extension `k ⊆ K` such that every element of `K` (outside `k`)
is transcendental over `k` and `K` is not separable over `k`?

Formalization notes:
* For a field extension `K / k`, saying that every element of `K \ k` is transcendental over `k`
  means `∀ x : K, x ∉ Set.range (algebraMap k K) → Transcendental k x` (equivalently, `k` is
  algebraically closed in `K`).
* General (not necessarily algebraic) separability of a field extension `K / k` is captured in
  Mathlib by `Algebra.IsGeometricallyReduced k K` (equivalently `AlgebraicClosure k ⊗[k] K`
  is reduced, or in characteristic `p`, `k^{1/p}` and `K` are linearly disjoint over `k`).
-/

namespace OMA.S_mo_131903

/-- There exists a field extension `K / k` such that every element of `K` outside `k` is
transcendental over `k`, yet `K` is not separable over `k`. -/
theorem main : ∃ (k K : Type) (_ : Field k) (_ : Field K) (_ : Algebra k K),
    (∀ x : K, x ∉ Set.range (algebraMap k K) → Transcendental k x) ∧
    ¬ Algebra.IsGeometricallyReduced k K := by
  sorry

end OMA.S_mo_131903
