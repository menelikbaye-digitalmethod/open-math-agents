import Mathlib

/-!
# A141412: denominators of the coefficients of the polynomials of A129891

Source: https://oeis.org/A141412
Polynomials: https://oeis.org/A129891
Stirling numbers: https://oeis.org/A000254

Conjecture (Michel Marcus, Oct 18 2018), as stated in the entry:
"Conjecture: T(n, k) = d(n+1, k+1), with d(n,k) = denominator(A000254(n, k)*k!/n!) where
A000254 are the unsigned Stirling numbers of the 1st kind. See d(n,k) in Farhi link."

Formalization notes.
* A129891 defines the polynomials by `P(0,x) = 1` and, for `n > 0`,
  `P(n,x) = (-1)^n/(n+1) + x * Sum_{i=0..n-1} ((-1)^i/(i+1)) * P(n-1-i,x)`.
  Below `u i = (-1)^i/(i+1)` and `P (n+1) = C (u (n+1)) + X * Sum_{i=0..n} C (u i) * P (n-i)`,
  which is the same rule.
* `T n k` is the denominator of the rational coefficient `[x^k] P(n,x)`; the triangle has
  `0 ≤ k ≤ n` (offset 0), and the data starts 1, 2, 1, 3, 1, 1, 4, 12, 2, 1, ...
* `Nat.stirlingFirst` is Mathlib's unsigned Stirling number of the first kind, i.e. A000254.
-/

namespace OMA.S_oeis_a141412

open Polynomial

/-- The coefficient sequence `u(i) = (-1)^i/(i+1)` used in A129891. -/
def u (i : ℕ) : ℚ := (-1) ^ i / (i + 1)

/-- The polynomials `P(n,x)` of A129891. -/
noncomputable def P : ℕ → ℚ[X]
  | 0 => 1
  | n + 1 => C (u (n + 1)) + X * ∑ i : Fin (n + 1), C (u i) * P (n - i)
decreasing_by omega

/-- A141412 as a triangle: the denominator of `[x^k] P(n,x)`. -/
noncomputable def T (n k : ℕ) : ℕ := ((P n).coeff k).den

/-- `d(n,k) = denominator(A000254(n,k) * k! / n!)`. -/
def d (n k : ℕ) : ℕ := ((Nat.stirlingFirst n k : ℚ) * k.factorial / n.factorial).den

theorem main : ∀ n k : ℕ, k ≤ n → T n k = d (n + 1) (k + 1) := by
  sorry

end OMA.S_oeis_a141412
