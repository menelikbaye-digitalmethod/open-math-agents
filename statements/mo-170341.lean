import Mathlib

/-! # A generalization of the Weil reciprocity law in a case of any two sections of line bundles on a curve
Source: https://mathoverflow.net/questions/170341

We test existence of the requested evaluation on the family `O(n·∞)` on
`ℙ¹(ℂ)`, for `n ≥ 0`. Sections in the affine coordinate are polynomials of
degree at most `n`. The argument `m` in `ev n s m` denotes the divisor `m·∞`.
For constant functions (sections of the trivial bundle) the specified product
is `c^m`. We even allow the right hand side to be *any* scalar depending on
the two bundles alone, rather than the exponential of an alternating form.
-/
namespace OMA.S_mo_170341

open Polynomial

theorem main :
    ∃ (ev : ℕ → ℂ[X] → ℕ → ℂ) (rhs : ℕ → ℕ → ℂ),
      (∀ (c : ℂ) (m : ℕ), c ≠ 0 → ev 0 (C c) m = c ^ m) ∧
      ∀ (n m : ℕ) (l k : ℂ[X]),
        l ≠ 0 → l.natDegree ≤ n → k ≠ 0 → k.natDegree ≤ m →
        ev m k n = rhs n m * ev n l m := by sorry

end OMA.S_mo_170341
