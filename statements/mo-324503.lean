import Mathlib

/-!
# SPP_n = TSPP_n * TSSCPP_{2n} for plane partition product formulas

Question: with the product formulas (as written in the question)
SPP_n = prod_{i,j=1}^n (i+j+n-1)/(i+j+j-2),
TSPP_n = prod_{1<=i<=j<=n} (i+j+n-1)/(i+j+j-2),
TSSCPP_{2n} = prod_{1<=i<=j<=n} (i+j+n-1)/(i+j+i-1),
the asker knows an algebraic proof of SPP_n = TSPP_n * TSSCPP_{2n} and asks for a combinatorial
reason.

Formalized here: the identity of these three rational products for the finite range
1 <= n <= 6 (the general n is not formalized). The products are taken literally from the
question; the plane partition interpretation is not formalized.

Source: https://mathoverflow.net/questions/324503
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_324503

/-- `SPP_n = prod_{i,j=1}^n (i+j+n-1)/(i+j+j-2)`. -/
def SPP (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 n,
    (((i : ℚ) + j + n - 1) / ((i : ℚ) + j + j - 2))

/-- `TSPP_n = prod_{1<=i<=j<=n} (i+j+n-1)/(i+j+j-2)`. -/
def TSPP (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc i n,
    (((i : ℚ) + j + n - 1) / ((i : ℚ) + j + j - 2))

/-- `TSSCPP_{2n} = prod_{1<=i<=j<=n} (i+j+n-1)/(i+j+i-1)`. -/
def TSSCPP2 (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc i n,
    (((i : ℚ) + j + n - 1) / ((i : ℚ) + j + i - 1))

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → SPP n = TSPP n * TSSCPP2 n := by sorry

end OMA.S_mo_324503
