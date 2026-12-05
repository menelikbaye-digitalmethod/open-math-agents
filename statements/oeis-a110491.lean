import Mathlib

/-!
# A110491: Expansion of e.g.f.: sqrt(1+2x)/sqrt(1-2x).

Source: https://oeis.org/A110491
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A110491 by Lechoslaw Ratajczak, Aug 04 2021:
Conjecture: {a(n-1), n>=1} is the T-transform of A093178, where T maps a sequence {b(n), n>=1} to
the sequence {c(n)} defined by c(n) = det(M_n), where M_n is the n X n matrix with elements
M_n(i,j) = b(2*j) for i>j and M_n(i,j) = b(i+j-1) for i<=j.

Conventions:
* A110491 has offset 0 (data: 1, 2, 4, 24, 144, 1440, 14400, 201600, ...). Its defining
  exponential generating function `g(x) = sqrt(1 + 2x) / sqrt(1 - 2x)` is real-analytic near 0,
  so `a(n)` is defined directly as `iteratedDeriv n g 0`.
* A093178 has offset 0 (`A093178(k) = if Even k then 1 else k`: 1, 1, 1, 3, 1, 5, 1, 7, ...).
  In the T-transform, `{b(k), k >= 1}` uses A093178's own 1-based indices `k = 1, 2, 3, ...`,
  i.e., `b(1) = 1, b(2) = 1, b(3) = 3, b(4) = 1, b(5) = 5, ...` (skipping `A093178(0) = 1`;
  checked against `det(M_n) = 1, 2, 4, 24, 144, 1440, 14400` for `n = 1..7`).
* Matrix entries `M n` are indexed by `i j : Fin n` (0-based), corresponding to 1-based indices
  `i₁ = i.1 + 1` and `j₁ = j.1 + 1`: `i₁ > j₁` is `j.1 < i.1` with entry `b (2 * (j.1 + 1))`, and
  `i₁ <= j₁` is `i.1 <= j.1` with entry `b (i.1 + j.1 + 1)`.
-/

namespace OMA.S_oeis_a110491

/-- A110491(n), the n-th coefficient of the e.g.f. `sqrt(1 + 2x) / sqrt(1 - 2x)` (offset 0). -/
noncomputable def a (n : ℕ) : ℝ :=
  iteratedDeriv n (fun x : ℝ => Real.sqrt (1 + 2 * x) / Real.sqrt (1 - 2 * x)) 0

/-- A093178(k): 1 if k is even, k if k is odd. -/
def b (k : ℕ) : ℤ :=
  if Even k then 1 else (k : ℤ)

/-- The n x n matrix M_n in the T-transform of A093178 (using 0-based `Fin n` indices). -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of (fun i j => if j.1 < i.1 then b (2 * (j.1 + 1)) else b (i.1 + j.1 + 1))

/-- The conjecture recorded in A110491: for all n >= 1, det(M_n) = a(n - 1). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ((M n).det : ℝ) = a (n - 1) := by
  sorry

end OMA.S_oeis_a110491
