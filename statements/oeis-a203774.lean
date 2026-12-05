import Mathlib

/-!
# OEIS A203774: Yanev's conjectured gamma-function formula for sqrt(v(2n)/v(2n-1)), v = A203773 the Vandermonde sequence using x^2 + y^2 applied to (0, 1, 1, 2, 2, ..., floor(n/2))

Source: https://oeis.org/A203774 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A203774: Square root of v(2n)/v(2n-1), where v=A203773.
(Clark Kimberling, Jan 05 2012; offset 1; data 1, 10, 390, 34000, 5255380, 1267531200, ...)
The conjecture, as the entry gives it:
  a(n) = gamma((1-i)*n)*gamma((1+i)*n)*sinh(n*Pi)/Pi (conjecture). - Velin Yanev, Nov 15 2016

Formalization notes:
* `v` is A203773, "Vandermonde sequence using x^2 + y^2 applied to (0,1,1,2,2,...,floor(n/2))",
  offset 1, data 1, 1, 2, 200, 160000, 24336000000, ... . A093883 (Kimberling's comment, to which
  A203773 refers) defines "Vandermonde sequence using f(x,y) applied to S" as the sequence whose
  n-th term is the product of f(s(j), s(k)) over 1 <= j < k <= n. Here f(x,y) = x^2 + y^2 and
  s(j) = floor(j/2), so v(n) is the product of floor(j/2)^2 + floor(k/2)^2 over 1 <= j < k <= n.
  It is written as in the Mathematica program of A203773, `Product[u, {k, 2, n}]` with
  `u = Product[f[j]^2 + f[k]^2, {j, 1, k - 1}]` and `f[j] = Floor[j/2]`: `j / 2` and `k / 2`
  below are natural-number (floor) divisions.
* `a n` is the entry's definition read literally in the real numbers: the real square root of
  the real quotient `v(2n) / v(2n-1)` (no rounding anywhere). For n >= 1 the index `2 * n - 1` is
  an exact subtraction. The proof file shows that this real number is the natural number
  n * prod_{k=1..n-1} (k^2 + n^2).
* The conjecture is stated for every n >= 1 (the entry has offset 1) as an identity of complex
  numbers: `gamma` is the complex gamma function `Complex.Gamma`, `i` is `Complex.I`, `sinh` is
  the complex hyperbolic sine evaluated at the real number n*Pi, and the real numbers a(n) and Pi
  are cast to the complex numbers.
* Controls proved in the proof file from these definitions: v(1), ..., v(6) = 1, 1, 2, 200,
  160000, 24336000000 (data of A203773) and a(1), ..., a(13) = 1, 10, 390, 34000, 5255380,
  1267531200, 439881715000, 207679463680000, 128024359806330000, 99861207456574720000,
  96148662977402249500000, 112000625784958629888000000, 155250403381700932802965000000 (all the
  data of A203774).
-/

namespace OMA.S_oeis_a203774

/-- A203773: the Vandermonde sequence using x^2 + y^2 applied to (0, 1, 1, 2, 2, ..., floor(n/2)),
i.e. the product of floor(j/2)^2 + floor(k/2)^2 over all 1 ≤ j < k ≤ n. -/
def v (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 2 n, ∏ j ∈ Finset.Icc 1 (k - 1), ((j / 2) ^ 2 + (k / 2) ^ 2)

/-- A203774(n): the square root of v(2n)/v(2n-1), as a real number. -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.sqrt ((v (2 * n) : ℝ) / (v (2 * n - 1) : ℝ))

/-- Yanev's conjecture: a(n) = gamma((1-i)*n) * gamma((1+i)*n) * sinh(n*Pi) / Pi for n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((a n : ℝ) : ℂ) = Complex.Gamma ((1 - Complex.I) * (n : ℂ)) *
      Complex.Gamma ((1 + Complex.I) * (n : ℂ)) *
      Complex.sinh ((n : ℂ) * (Real.pi : ℂ)) / (Real.pi : ℂ) := by
  sorry

end OMA.S_oeis_a203774
