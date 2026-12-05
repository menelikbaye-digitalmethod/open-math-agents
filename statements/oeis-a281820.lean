import Mathlib

/-!
# OEIS A281820: Bala's tail sums for Gosper's zeta(3) series

Source: https://oeis.org/A281820
Credit: Sudharsan Rajendiran

A281820(n) / A281821(n) (offset 1) is the reduced form of
`S(n) = Sum_{k=1..n} (30k - 11) / (4 (2k-1) k^3 binomial(2k,k)^2)` (S(1) = 19/16,
S(2) = 4153/3456, ...); by Gosper's identity `S(n) → zeta(3)`. Peter Bala conjectured
(Jan 17 2022) that
`Sum_{n ≥ k+1} 1/(n binomial(n,k)^2 binomial(n+k,k)^2 (n-k)^2) = zeta(3) - A281820(k)/A281821(k)`.

Conventions: since `A281820(k)/A281821(k) = S(k)`, the right-hand side is `zeta(3) - S(k)`, with
`zeta(3)` the real part of `riemannZeta 3` (which is real). The sum over `n ≥ k + 1` is written
with `n = i + k + 1`, `i ≥ 0`, as a `HasSum` in `ℝ` (all terms are positive). We state it for all
`k ≥ 1` (the offset of A281820). The entry also displays the left side as
`Sum_{n ≥ k+1} 1/(n^3 (n^2-1)^2 ... (n^2-k^2)^2)`; that expression equals the binomial form only
after multiplying by `(k!)^4` (they agree for `k = 1` only), and numerically it is the binomial
form that equals `zeta(3) - S(k)`, so we state the binomial form.
-/

namespace OMA.S_oeis_a281820

/-- `S(n) = Sum_{k=1..n} (30k - 11) / (4 (2k-1) k^3 binomial(2k,k)^2)`. -/
def S (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n,
    ((30 * k - 11 : ℤ) : ℚ) / (4 * (2 * k - 1) * k ^ 3 * ((2 * k).choose k : ℚ) ^ 2)

/-- A281820(n): the numerator of `S(n)`. -/
def a (n : ℕ) : ℤ := (S n).num

theorem main : ∀ k : ℕ, 1 ≤ k →
    HasSum (fun i : ℕ =>
        1 / (((i + k + 1 : ℕ) : ℝ) * (((i + k + 1).choose k : ℕ) : ℝ) ^ 2 *
          (((i + 2 * k + 1).choose k : ℕ) : ℝ) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ 2))
      ((riemannZeta 3).re - (S k : ℝ)) := by
  sorry

end OMA.S_oeis_a281820
