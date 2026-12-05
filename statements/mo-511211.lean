import Mathlib

/-!
# Monotonicity of a real-axis pseudospectral barrier for tridiagonal Toeplitz matrices

Source: https://mathoverflow.net/questions/511211
Credit: Sudharsan Rajendiran

For `0 < a < 1` let `A_n(a) = tridiag(a, 0, 1)` be the `n × n` real matrix with `1` on the
superdiagonal, `a` on the subdiagonal and `0` elsewhere. Its eigenvalues are
`μ_k = 2 √a cos(k π / (n + 1))`, `k = 1, …, n`, in decreasing order. Let
`s_n(x) = s_min(x I_n - A_n(a))` be the smallest singular value, and define the real-axis barrier
`η_n(a) = max_{1 ≤ k ≤ n-1} max_{x ∈ [μ_{k+1}, μ_k]} s_n(x)`.
The question asks whether `η_{n+1}(a) ≤ η_n(a)` for all `0 < a < 1` and `n ≥ 2`; we state that
it holds (the inequality is confirmed numerically for `n ≤ 15` and several values of `a`).

Conventions: indices are `Fin n` (0-based), so entry `(i, j)` of `A_n(a)` is `1` if
`j = i + 1`, `a` if `i = j + 1`, and `0` otherwise. The smallest singular value of a square
real matrix `B` is `min_{‖v‖₂ = 1} ‖B v‖₂`, written as an infimum over unit vectors for the
Euclidean norm `‖w‖₂ = √(∑ i, w i ^ 2)`. The maxima are written as suprema (they are attained
by continuity and compactness).
-/

namespace OMA.S_mo_511211

/-- The tridiagonal Toeplitz matrix `tridiag(a, 0, 1)` of size `n`. -/
noncomputable def A (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then 1 else if (i : ℕ) = (j : ℕ) + 1 then a else 0

/-- The smallest singular value of a square real matrix, as `min_{‖v‖₂ = 1} ‖B v‖₂`. -/
noncomputable def sMin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin n → ℝ, ∑ i, v i ^ 2 = 1 ∧ r = Real.sqrt (∑ i, (B.mulVec v) i ^ 2)}

/-- The eigenvalue `μ_k = 2 √a cos(k π / (n + 1))` of `A n a`. -/
noncomputable def μ (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  2 * Real.sqrt a * Real.cos ((k : ℝ) * Real.pi / ((n : ℝ) + 1))

/-- The real-axis barrier `η_n(a)`: the largest value of `s_min(x I - A_n(a))` over `x` in the
gaps `[μ_{k+1}, μ_k]`, `1 ≤ k ≤ n - 1`. -/
noncomputable def η (n : ℕ) (a : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ x : ℝ, μ n a (k + 1) ≤ x ∧ x ≤ μ n a k ∧
    r = sMin (x • (1 : Matrix (Fin n) (Fin n) ℝ) - A n a)}

theorem main :
    ∀ a : ℝ, 0 < a → a < 1 → ∀ n : ℕ, 2 ≤ n → η (n + 1) a ≤ η n a := by
  sorry

end OMA.S_mo_511211
