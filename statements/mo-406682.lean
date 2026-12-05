import Mathlib

/-!
# (n-2)-degree curve passing through n(n-1)/2 midpoints

Source: https://mathoverflow.net/questions/406682
Credit: @marcusbuffett

Question (MathOverflow 406682). Given `n` points in the plane, consider the `n(n-1)/2`
midpoints of the segments joining two of them. For `n = 4` the six midpoints lie on a conic
(the nine-point conic). Is there, for every `n`, a curve of degree `n - 2` passing through all
these `n(n-1)/2` midpoints?

`main` states the claim for every `n ≥ 3` and every `n` distinct points in the plane.

Conventions:
* A point of the plane is an element of `ℝ × ℝ`.
* A curve of degree at most `d` is the zero set of a nonzero real polynomial
  `∑_{i + j ≤ d} a i j * x ^ i * y ^ j`; `a i j` is the coefficient of `x ^ i * y ^ j`, and
  nonzero means that some coefficient `a i j` with `i + j ≤ d` is nonzero. Coefficients with
  `i + j > d` are ignored.
* The midpoint of `p` and `q` is `((p.1 + q.1) / 2, (p.2 + q.2) / 2)`.
-/

namespace OMA.S_mo_406682

/-- The value at `p` of the polynomial `∑_{i + j ≤ d} a i j * x ^ i * y ^ j`. -/
def polyEval (d : ℕ) (a : ℕ → ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - i), a i j * p.1 ^ i * p.2 ^ j

/-- The midpoint of the segment from `p` to `q`. -/
noncomputable def mid (p q : ℝ × ℝ) : ℝ × ℝ := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

/-- For every `n ≥ 3` and every `n` distinct points of the plane, some curve of degree at most
`n - 2` passes through all midpoints of pairs of the points. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ P : Fin n → ℝ × ℝ, Function.Injective P →
    ∃ a : ℕ → ℕ → ℝ, (∃ i j, i + j ≤ n - 2 ∧ a i j ≠ 0) ∧
      ∀ k l : Fin n, k < l → polyEval (n - 2) a (mid (P k) (P l)) = 0 := by
  sorry

end OMA.S_mo_406682
