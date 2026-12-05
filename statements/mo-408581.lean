import Mathlib

/-!
# A determinant formula for the plane-partition product r_k(x)

For k >= 1 let r_k(x) = prod_{j=1}^k ((x+j)/j)^(min(j, k-j)). The question states that
by direct computation
r_k(x) = det ( binom(x + floor(k/2) + i + j, floor(k/2) + j) )_{i,j = 0}^{floor((k-1)/2)}.

This formalizes the finite special cases of that stated determinant identity with
1 <= k <= 7 and x = 0, ..., 8 (x a natural number, everything computed in the rationals).
The combinatorial interpretation asked for in the question is not formalized.

Source: https://mathoverflow.net/questions/408581

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_408581

/-- `r_k(x) = prod_{j=1}^k ((x+j)/j)^(min j (k-j))`. -/
def r (k x : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 k, (((x : ℚ) + j) / j) ^ (min j (k - j))

/-- The determinant of the matrix `(binom(x + floor(k/2) + i + j, floor(k/2) + j))`,
`0 <= i, j <= floor((k-1)/2)`. -/
def D (k x : ℕ) : ℚ :=
  Matrix.det (Matrix.of fun i j : Fin ((k - 1) / 2 + 1) =>
    ((Nat.choose (x + k / 2 + (i : ℕ) + (j : ℕ)) (k / 2 + (j : ℕ)) : ℕ) : ℚ))

theorem main : ∀ k x : ℕ, 1 ≤ k → k ≤ 7 → x ≤ 8 → r k x = D k x := by sorry

end OMA.S_mo_408581
