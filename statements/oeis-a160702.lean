import Mathlib

/-!
# OEIS A160702: generalized Somos-4 recurrence for Hankel transforms

Source: https://oeis.org/A160702
Credit: Sudharsan Rajendiran

A160702 is the case `r = 1`, `s = 2` of the family `a(0) = a(1) = a(2) = 1`,
`a(n) = r a(n-1) + s Sum_{k=0..n-2} a(k) a(n-1-k)` for `n ≥ 3`. The OEIS entry conjectures
that, in general, the Hankel transform `h(n)` of `a(n+1)` satisfies the generalized Somos-4
recurrence `h(n) = (s^2 h(n-1) h(n-3) + s^3 (2s + r - 2) h(n-2)^2) / h(n-4)`.

Conventions: `r s : ℤ` are arbitrary integers; the Hankel transform is
`h(n) = det (a(i + j + 1))_{0 ≤ i, j ≤ n}` (an `(n+1) × (n+1)` determinant, so `h(0) = a(1)`,
matching A160703 for `r = 1`, `s = 2`). The recurrence is stated with the denominator multiplied
across, `h(n) h(n-4) = s^2 h(n-1) h(n-3) + s^3 (2s + r - 2) h(n-2)^2`, for all `n ≥ 4`.
-/

namespace OMA.S_oeis_a160702

/-- The general sequence: `a(0) = a(1) = a(2) = 1` and, for `n ≥ 3`,
`a(n) = r a(n-1) + s Sum_{k=0..n-2} a(k) a(n-1-k)`. -/
def gen (r s : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => r * gen r s (n + 2) + s * ∑ k : Fin (n + 2), gen r s k * gen r s (n + 2 - k)
decreasing_by all_goals omega

/-- A160702 itself is the case `r = 1`, `s = 2`. -/
def a (n : ℕ) : ℤ := gen 1 2 n

/-- The Hankel transform of `gen r s (n + 1)`: `h(n) = det (gen r s (i + j + 1))_{0 ≤ i, j ≤ n}`. -/
def hankel (r s : ℤ) (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin (n + 1) => gen r s (i.val + j.val + 1)).det

theorem main :
    ∀ r s : ℤ, ∀ n ≥ 4, hankel r s n * hankel r s (n - 4) =
      s ^ 2 * hankel r s (n - 1) * hankel r s (n - 3) +
        s ^ 3 * (2 * s + r - 2) * hankel r s (n - 2) ^ 2 := by
  sorry

end OMA.S_oeis_a160702
