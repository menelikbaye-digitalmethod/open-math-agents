import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Defs

/-!
# Intersections of algebraic surfaces with hypercubes of a d-dimensional grid

Source: https://mathoverflow.net/questions/341331
Credit: @yhay81

The question takes the closed unit cubes `c_f = {f + x : 0 ≤ xᵢ ≤ 1}` with `f ∈ ℤ^d`,
`1 ≤ fᵢ ≤ n`, says that a polynomial `p` intersects a set `S` when `p` has a zero in `S`, and
asks how many of these cubes a polynomial of degree `Δ` can intersect.

The only answer starts with the case `d = 1`: a univariate polynomial `p` of degree `Δ` hits
at most `Δ` of the unit intervals, which it calls well known; its bounds for `d ≥ 2` are built
on this case. Stated here, for `d = 1` with the closed intervals `[k, k + 1]`, `1 ≤ k ≤ n`, of
the question:

* the correct bound: a nonzero real polynomial hits at most `2 · deg p` of these intervals;
* the answer's bound `deg p` is false (for instance `p = X - 2` and `n = 2`: the root `2` lies
  in both `[1, 2]` and `[2, 3]`).

Not stated here: the question for `d ≥ 2` and the bounds the answer derives for it.
-/

namespace OMA.S_mo_341331

open Polynomial

/-- The indices `k ∈ {1, …, n}` such that `p` has a zero in the closed interval `[k, k + 1]`. -/
def hits (p : ℝ[X]) (n : ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ k ≤ n ∧ ∃ x ∈ Set.Icc (k : ℝ) (k + 1), p.eval x = 0}

theorem main :
    (∀ (p : ℝ[X]), p ≠ 0 → ∀ n : ℕ, (hits p n).ncard ≤ 2 * p.natDegree) ∧
    ¬ (∀ (p : ℝ[X]), p ≠ 0 → ∀ n : ℕ, (hits p n).ncard ≤ p.natDegree) := by
  sorry

end OMA.S_mo_341331
