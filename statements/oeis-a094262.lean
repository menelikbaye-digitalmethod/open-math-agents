import Mathlib

/-!
# A094262: Triangle read by rows: T(n,k) is the number of rooted trees with k nodes which are
disjoint sets of labels with union {1..n}. If a node has an empty set of labels then it must have
at least two children.

Source: https://oeis.org/A094262
Credit: @xor2k

Tom Copeland (Jun 12 2015), in the formula section of A094262:
  Apparently, a raising operator for bivariate polynomials P(n,u,z) having these coefficients is
  R = (u+z)^2 * z * d/dz with P(0,u,z) = z. E.g., R P(1,u,z) = R^2 P(0,u,z) = R^2 z = u^4 z +
  6 u^3 z^2 + 12 u^2 z^3 + 10 u z^4 + 3 z^5 = P(2,u,z).
(Peter Bala, Jun 14 2016, writes the univariate form R(n+1,z) = (1 + z)^2*z*d/dz(R(n,z)) and the
coefficient recurrence T(n+1,k) = k*T(n,k) + 2*(k - 1)*T(n,k-1) + (k - 2)*T(n,k-2), saying
the raising operator was conjectured above by Copeland; that sentence of Copeland is stated here.)

Conventions:
* Definition of the triangle (review flag). The entry's ORIGINAL name is used as definition:
  the p-th row (p >= 1) contains T(i,p) for i = 1..2p-1, where these numbers are the coefficients
  of the formula Sum_{i=1..2p-1} T(i,p) * C(n-p,i-1) generating S2(n, n-p+1) (Stirling numbers
  of the second kind). Writing N = n-p+1 this is the n-th diagonal identity
  Stirling2(N + n - 1, N) = Sum_{k=1..2n-1} T(n,k) * binomial(N - 1, k - 1), N >= 1.
  Bala's restatement writes binomial(N - n, k - 1); that is an index typo of the entry (for n = 2
  it is off for every N >= 2, while binomial(N - 1, k - 1) holds), so the DATA force N - 1.
  Since the binomials C(N-1,i-1) form a basis (Newton's forward difference formula), the
  coefficient T(n,k) is the (k-1)-th forward difference at N = 1 of N -> Stirling2(N + n - 1, N);
  `T n k` is defined so (as function of m = N - 1) for 1 <= k <= 2n-1 and is 0 outside the
  row. The current name (rooted trees with set labels) is not used as definition.
* Stirling numbers of the second kind are defined by the usual recurrence (`stirling2`).
* The bivariate polynomials live in ℤ[u][z] = `Polynomial (Polynomial ℤ)`: z is the outer
  variable `X`, u is the constant `C X`, and d/dz is `Polynomial.derivative`. By the example
  (R z = P(1), R^2 z = P(2) with coefficients 1,6,12,10,3 = row 3) P(n,u,z) has degree 2n+1 and
  P(n,u,z) = Sum_{k=1..2n+1} T(n+1,k) u^(2n+1-k) z^k (row n+1, homogeneous). The claim is
  P(0,u,z) = z and R P(n,u,z) = P(n+1,u,z) for every n >= 0, as an identity in ℤ[u][z].
  Comparing coefficients of u^(2n+3-k) z^k it is equivalent to Bala's recurrence read as
  T(n+1,k) = k*T(n,k) + 2*(k-1)*T(n,k-1) + (k-2)*T(n,k-2); Bala writes T(n,k) on the left, an
  index typo (the literal reading fails on DATA, e.g. T(2,2) = 2 is not 2*2 + 2*1), the DATA
  force T(n+1,k).

Numerical check: a Python copy of the definition gives 1, 1, 2, 1, 1, 6, 12, 10, 3, 1, 14, 61,
124, 131, 70, 15, 1, 30, 240, 890, ... ; compared with DATA: identical for all 49 terms. The
diagonal identity with binomial(N - 1, k - 1) was checked for n < 8, N < 30, and the polynomial
identity R P(n) = P(n+1) for n < 8.
-/

namespace OMA.S_oeis_a094262

open Polynomial

/-- Stirling numbers of the second kind. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

/-- `fwd k g m` is the k-th forward difference of g at m. -/
def fwd : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, g => g
  | k + 1, g => fwd k (fun m => g (m + 1) - g m)

/-- The n-th diagonal N -> Stirling2(N + n - 1, N), written as a function of m = N - 1. -/
def diag (n : ℕ) (m : ℕ) : ℤ := stirling2 (m + n) (m + 1)

/-- A094262: the coefficient of binomial(N - 1, k - 1) in Stirling2(N + n - 1, N), row n >= 1,
column 1 <= k <= 2n-1 (0 outside the row). -/
def T (n k : ℕ) : ℤ := if 1 ≤ k ∧ k ≤ 2 * n - 1 then fwd (k - 1) (diag n) 0 else 0

/-- The variable u of ℤ[u][z]. -/
noncomputable def u : Polynomial (Polynomial ℤ) := C X

/-- The variable z of ℤ[u][z]. -/
noncomputable def z : Polynomial (Polynomial ℤ) := X

/-- Copeland's P(n,u,z): the homogeneous polynomial with the coefficients of row n + 1. -/
noncomputable def P (n : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ k ∈ Finset.Icc 1 (2 * n + 1), (T (n + 1) k : Polynomial (Polynomial ℤ)) * u ^ (2 * n + 1 - k) * z ^ k

/-- Copeland's raising operator R = (u+z)^2 * z * d/dz. -/
noncomputable def R (p : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  (u + z) ^ 2 * z * derivative p

/-- Copeland's conjecture: R is a raising operator for P with P(0,u,z) = z. -/
theorem main : P 0 = z ∧ ∀ n : ℕ, R (P n) = P (n + 1) := by
  sorry

end OMA.S_oeis_a094262
