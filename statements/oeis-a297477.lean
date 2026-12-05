import Mathlib

/-!
# A297477: the characteristic polynomial, eigenvalues and norms of Granvik's matrix M_n

Source: https://oeis.org/A297477
Credit: @ivillar

Status: known result (Wolfdieter Lang, Feb 02 2018), with one sign corrected: the entry prints
Det(M_n) = P(n, 0) = T(n, 0) = (-1)^n*n = A181983(n), but A181983(n) = (-1)^(n+1)*n and
P(n, 0) = T(n, 0) = (-1)^(n+1)*n (for instance Det(M_1) = 1 and Det(M_2) = -2); `main` states
Det(M_n) = P(n, 0) = (-1)^(n+1)*n.

A297477 (Mats Granvik, Dec 30 2017): triangle read by rows, T(n, k) is the coefficient of x^k of
the characteristic polynomial P(n, x) of the n X n matrix M_n with entries M(i, j) = 1 if i = 1 or
j = 1, -1 if i = j > 1, and 0 otherwise; data 0; 1, -1; -2, 0, 1; 3, 3, -1, -1; ...

Comment of Wolfdieter Lang, Feb 02 2018: P(n, x) = Det(M_n - x*1_n) satisfies the recurrence
P(n, x) = -z*P(n-1, x) + (-1)^(n-1)*z^(n-2) for n >= 2, with P(1, x) = y, where y = 1-x and
z = 1+x. The solution is P(n, x) = y*(-z)^(n-1) - (n-1)*(-z)^(n-2) = (-1)^n*(1 + x)^(n-2)*(x^2 - n).
After picking the coefficient of x^k this becomes the formula for T(n, k) of the formula section,
T(n, k) = (-1)^(n+1)*n for k = 0, (-1)^(n+1)*n*(n-2) for k = 1, and
(-1)^n*(binomial(n-2, k-2) - n*binomial(n-2, k)) for k >= 2. The determinant of M_n is P(n, 0).
The eigenvalues of M_n are +1 for n = 1 and for n >= 2 they are +sqrt(n), -sqrt(n), and n-2 times
-1. Therefore the spectral radius (absolute value of the maximal eigenvalue) is sqrt(n), and the
spectral norm of M_n (square root of the maximal eigenvalue of (M_n)^+ M_n) is also sqrt(n).

Formalization: indices run over Fin n, so the first row and column of M_n have index 0. `P n` is
Det(M_n - x*1_n) in ℤ[x]. The formula for T(n, k) is stated for n >= 2 in the single form
(-1)^n*([k >= 2]*binomial(n-2, k-2) - n*binomial(n-2, k)), which gives the three cases above.
`MR n` is M_n as a real matrix; its eigenvalues are the roots, with multiplicity, of its
characteristic polynomial (there are n real roots, so these are all the eigenvalues). The
spectral radius claim says that every eigenvalue has absolute value at most sqrt(n) and one has
absolute value sqrt(n). Since M_n is real, (M_n)^+ = (M_n)ᵀ, and the spectral norm claim says
that the largest eigenvalue of (M_n)ᵀ M_n is n: every real eigenvalue is at most n and n is one.
-/

namespace OMA.S_oeis_a297477

open Polynomial

/-- M_n: entries 1 in the first row and column, -1 on the rest of the diagonal, 0 elsewhere. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if (i : ℕ) = 0 ∨ (j : ℕ) = 0 then 1 else if i = j then -1 else 0

/-- P(n, x) = Det(M_n - x*1_n). -/
noncomputable def P (n : ℕ) : ℤ[X] :=
  ((M n).map C - (X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X])).det

/-- M_n as a real matrix. -/
def MR (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (M n).map (Int.cast : ℤ → ℝ)

/-- Lang's results on M_n, with the sign of the determinant corrected. -/
theorem main :
    (P 1 = 1 - X ∧
      ∀ n : ℕ, 2 ≤ n → P n = -(1 + X) * P (n - 1) + (-1) ^ (n - 1) * (1 + X) ^ (n - 2)) ∧
    (∀ n : ℕ, 2 ≤ n →
      P n = (1 - X) * (-(1 + X)) ^ (n - 1) - ((n : ℤ[X]) - 1) * (-(1 + X)) ^ (n - 2) ∧
      P n = (-1) ^ n * (1 + X) ^ (n - 2) * (X ^ 2 - (n : ℤ[X]))) ∧
    (∀ n k : ℕ, 2 ≤ n → (P n).coeff k =
      (-1) ^ n * ((if 2 ≤ k then ((n - 2).choose (k - 2) : ℤ) else 0) - n * (n - 2).choose k)) ∧
    (∀ n : ℕ, 1 ≤ n → (M n).det = (P n).eval 0 ∧ (M n).det = (-1) ^ (n + 1) * n) ∧
    ((MR 1).charpoly.roots = {1} ∧
      ∀ n : ℕ, 2 ≤ n → (MR n).charpoly.roots =
        Real.sqrt n ::ₘ (-Real.sqrt n) ::ₘ Multiset.replicate (n - 2) (-1)) ∧
    (∀ n : ℕ, 1 ≤ n → (∀ μ ∈ (MR n).charpoly.roots, |μ| ≤ Real.sqrt n) ∧
      ∃ μ ∈ (MR n).charpoly.roots, |μ| = Real.sqrt n) ∧
    (∀ n : ℕ, 1 ≤ n → (∀ μ ∈ ((MR n).transpose * MR n).charpoly.roots, μ ≤ n) ∧
      (n : ℝ) ∈ ((MR n).transpose * MR n).charpoly.roots) := by
  sorry

end OMA.S_oeis_a297477
