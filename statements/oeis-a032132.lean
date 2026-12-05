import Mathlib

/-!
# OEIS A032132: series-reduced dyslexic planted planar trees with n leaves

Source: https://oeis.org/A032132
Credit: Sudharsan Rajendiran

In a comment on A032132, Petros Hadjicostas (2018) considers the numbers `b(m, n)` of A-clusters
with `m` cells and `n` outside edges (not counting the root edge) of Devadoss and Read (2001), with
`A(y) = B(1, y)` where `A` is the g.f. of A032132. Their bivariate g.f. satisfies (Devadoss and
Read, Eq. (3.1), with the missing factor `x` restored as in the comment)
`B(x,y) = y + (x/2) (B(x,y)^2/(1 - B(x,y)) + (1 + B(x,y)) B(x^2,y^2)/(1 - B(x^2,y^2)))`,
and `B(x,y) = y + x y^2 + (x^2 + x) y^3 + (2x^3 + 3x^2 + x) y^4 + ...`. The comment states the
conjecture that `b(2, n) = A024206(n-1)` for `n ≥ 2`, where A024206(k) = `⌊(k+1)^2/4⌋ - 1`
(offset 1, data 0, 1, 3, 5, 8, ...). We state: `b(2, n) = ⌊n^2/4⌋ - 1` for all `n ≥ 2`.

Conventions: `B` is a power series in `y` with coefficients in `ℚ[x]`, so `b(m, n)` is the
coefficient of `x^m` in the coefficient of `y^n`. `B(x^2, y^2)` is `doubled B`, whose `y^(2k)`
coefficient is the `y^k` coefficient of `B` with `x` replaced by `x^2` (`Polynomial.expand ℚ 2`)
and whose odd coefficients vanish. The functional equation is stated with the denominators
multiplied across; together with `B(x, 0) = 0` it determines `B` uniquely. The closed form of
A024206 is its listed formula `a(k) = ⌊(k+1)^2/4⌋ - 1`, written with natural division.
-/

namespace OMA.S_oeis_a032132

open PowerSeries

/-- `B(x^2, y^2)` for a power series `B` in `y` over `ℚ[x]`. -/
noncomputable def doubled (B : PowerSeries (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k => if Even k then Polynomial.expand ℚ 2 (coeff (k / 2) B) else 0

/-- The Devadoss-Read functional equation for the A-cluster g.f. `B(x, y)`, with denominators
multiplied across: `2 (B - y) (1 - B) (1 - B2) = x (B^2 (1 - B2) + (1 + B) B2 (1 - B))`
where `B2 = B(x^2, y^2)`. -/
def IsClusterGF (B : PowerSeries (Polynomial ℚ)) : Prop :=
  constantCoeff B = 0 ∧
    2 * (B - X) * (1 - B) * (1 - doubled B) =
      C Polynomial.X * (B ^ 2 * (1 - doubled B) + (1 + B) * doubled B * (1 - B))

/-- Conjecture: `b(2, n) = A024206(n-1) = ⌊n^2/4⌋ - 1` for `n ≥ 2`. -/
theorem main :
    ∀ B : PowerSeries (Polynomial ℚ), IsClusterGF B →
      ∀ n : ℕ, 2 ≤ n → (coeff n B).coeff 2 = ((n ^ 2 / 4 - 1 : ℕ) : ℚ) := by
  sorry

end OMA.S_oeis_a032132
