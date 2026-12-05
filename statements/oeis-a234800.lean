import Mathlib

/-!
# OEIS A234800: first occurrence of n in A234323 (zeta zeros in 1/2 + i[n, n+1))

Source: https://oeis.org/A234800
Credit: Sudharsan Rajendiran

A234323(n) (offset 1) is the number of nontrivial zeros of the Riemann zeta function in the
interval `1/2 + i[n, n+1)` of the critical line, and A234800(k) is the first `n` with
A234323(n) = k: `1, 14, 111, 5826, 85865, ...`. Simon Plouffe and Robert G. Wilson v conjecture
(Dec 2013) that the value `0` occurs only finitely often in A234323, since the average of
A234323(n) grows like `log(n)/(2 Pi)`.

Formalization conventions.
* A234323(n) = 0 means that `zeta(1/2 + i t) ≠ 0` for every real `t` with `n <= t < n + 1`
  (Mathlib's `riemannZeta`). The conjecture is that the set of `n >= 1` with this property is
  finite.
-/

namespace OMA.S_oeis_a234800

/-- A234323(n) = 0: the critical line segment `1/2 + i[n, n+1)` contains no zero of zeta. -/
def NoZero (n : ℕ) : Prop :=
  ∀ t : ℝ, (n : ℝ) ≤ t → t < n + 1 → riemannZeta (1 / 2 + t * Complex.I) ≠ 0

theorem main : Set.Finite {n : ℕ | 1 ≤ n ∧ NoZero n} := by
  sorry

end OMA.S_oeis_a234800
