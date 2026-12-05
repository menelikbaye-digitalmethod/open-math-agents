import Mathlib

/-!
# OEIS A126127: Inverse square of A061554.

Source: https://oeis.org/A126127

A126127 (offset 0) is the triangle T(n,k), 0 <= k <= n, read by rows, with T = M^(-2), where M is
the triangle A061554, M(n,k) = binomial(n, floor((n-k)/2)) for 0 <= k <= n (the rows of Pascal's
triangle sorted into descending order). Data (rows 0 to 4): 1; -2, 1; -1, -2, 1; 5, -3, -2, 1;
2, 9, -5, -2, 1.

Conjecture (Robert Israel, Jul 07 2019), in the formula section of A126127:
  G.f. as triangle (conjectured): (1-x)*(1-x+x^2)/(1-x*y+3*x^2-x^3*y+x^4).

Formalization. `M n k` is binomial(n, floor((n-k)/2)) for k <= n and 0 for k > n, so M is lower
triangular with ones on the diagonal. `block N` is its leading N x N block, a matrix over ℚ, and
`⁻¹` is the matrix inverse. Since M is lower unitriangular, the leading N x N block of M^(-2) is
the inverse of the square of the leading N x N block of M; so T(n,k) is entry (n,k) of
`(block N ^ 2)⁻¹` for every N > max(n,k), and this entry is 0 for k > n. The g.f. as triangle is
Sum_{n,k >= 0} T(n,k) x^n y^k; the conjectured g.f. is the bivariate power series `G` over ℚ in
x = `X 0` and y = `X 1`, where the inverse of the denominator (whose constant term is 1) is taken
in the power series ring. The claim is that the coefficient of x^n y^k in `G` equals T(n,k) for
all n and k, computed in every leading block that contains row n and column k.
-/

namespace OMA.S_oeis_a126127

open MvPowerSeries

/-- A061554 as a triangle: M(n,k) = binomial(n, floor((n-k)/2)) for k <= n, and 0 for k > n. -/
def M (n k : ℕ) : ℚ := if k ≤ n then (n.choose ((n - k) / 2) : ℚ) else 0

/-- The leading N x N block of M. -/
def block (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i j => M i j

/-- The conjectured g.f. (1-x)*(1-x+x^2)/(1-x*y+3*x^2-x^3*y+x^4), with x = X 0 and y = X 1. -/
noncomputable def G : MvPowerSeries (Fin 2) ℚ :=
  (1 - X 0) * (1 - X 0 + X 0 ^ 2) * (1 - X 0 * X 1 + 3 * X 0 ^ 2 - X 0 ^ 3 * X 1 + X 0 ^ 4)⁻¹

/-- Israel's conjecture: the coefficient of x^n y^k in `G` is entry (n,k) of M^(-2), computed in
any leading block of size N > max(n,k). -/
theorem main : ∀ (N n k : ℕ) (hn : n < N) (hk : k < N),
    coeff (Finsupp.single 0 n + Finsupp.single 1 k) G = (block N ^ 2)⁻¹ ⟨n, hn⟩ ⟨k, hk⟩ := by
  sorry

end OMA.S_oeis_a126127
