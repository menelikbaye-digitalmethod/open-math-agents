import Mathlib

/-!
# A355401: Triangle read by rows: T(n, k) = Sum_{i=1..n-k} inverse-q-binomial(n-k-1, i-1) * q-binomial(n-2+i, n-2) for 0 < k < n with initial

Source: https://oeis.org/A355401
Credit: @timlantin

The entry (Werner Schulte, Jun 30 2022) gives the general construction in its comments:

  "For some fixed integer q define the infinite lower triangular matrix M_q by M(q; n, 0) = 0 for
  n > 0, and M(q; n, n) = 1 for n >= 0, and M(q; n, k) = M(q; n-1, k-1) + q^(k-1) * M(q; n-1, k)
  for 0 < k < n. Then the matrix inverse I_q = M_q^(-1) exists, and M(q; n, k) = [n-1, k-1]_q for
  0 < k <= n. Next define the triangle T_q by
  T(q; n, k) = Sum_{i=0..n-k} I(q; n-k, i) * M(q; n-1+i, n-1) for 0 < k <= n and T(q; n, 0) = 0^n
  for n >= 0. For q = 1 see A097805 and for q = 2 see this triangle."

and then states (comments, general q; the formula section repeats them for q = 2):

  "Conjecture: T(q; n+1, 1) = q^(n*n-n) for n >= 0."
  "Conjecture: T(q; n, k) = q^((n-k-1)*(n-k)) * M(q; n, k) for 0 <= k <= n."

`main` is the conjunction of these two conjectures, for every integer q (q = 2 is the triangle
A355401 itself, where M(2; n, k) = A022166(n-1, k-1) and q^(n*n-n) = A053763(n)).

Not included: the entry's third conjecture, about g(q; n) and the matrix inverse R_q = T_q^(-1).

Conventions.
* `M q n k` is M(q; n, k), with M(q; n, k) = 0 above the diagonal (lower triangular); the
  recursion below then also yields M(q; n, n) = 1.
* M_q is infinite, lower triangular with unit diagonal, so row n of its inverse is row n of the
  inverse of any finite leading truncation of size > n. `I q n i` is read off the truncation of
  size n + 1, using Mathlib's matrix inverse (`Matrix.inv`), which is a genuine two-sided inverse
  here because the truncation is lower triangular with unit diagonal, hence has determinant 1.
* Exponents are natural numbers. In the second conjecture the exponent (n-k-1)*(n-k) is 0 when
  k = n, with either the integer or the truncated reading of n-k-1. `0 ^ n` is 1 for n = 0.
-/

namespace OMA.S_oeis_a355401

/-- M(q; n, k): M(q; n, 0) = 0 for n > 0, M(q; n, k) = 0 for k > n, and
M(q; n, k) = M(q; n-1, k-1) + q^(k-1) * M(q; n-1, k) for k > 0 (so M(q; n, n) = 1). -/
def M (q : ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => M q n k + q ^ k * M q n (k + 1)

/-- The leading N × N truncation of M_q. -/
def Mtrunc (q : ℤ) (N : ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => M q i j

/-- I(q; n, i), the (n, i) entry of the matrix inverse of M_q (0 above the diagonal). -/
noncomputable def I (q : ℤ) (n i : ℕ) : ℤ :=
  if h : i ≤ n then (Mtrunc q (n + 1))⁻¹ (Fin.last n) ⟨i, Nat.lt_succ_of_le h⟩ else 0

/-- T(q; n, k) = Sum_{i=0..n-k} I(q; n-k, i) * M(q; n-1+i, n-1) for 0 < k <= n,
and T(q; n, 0) = 0^n. -/
noncomputable def T (q : ℤ) (n k : ℕ) : ℤ :=
  if k = 0 then 0 ^ n
  else ∑ i ∈ Finset.range (n - k + 1), I q (n - k) i * M q (n - 1 + i) (n - 1)

theorem main : ∀ q : ℤ,
    (∀ n : ℕ, T q (n + 1) 1 = q ^ (n * n - n)) ∧
    (∀ n k : ℕ, k ≤ n → T q n k = q ^ ((n - k - 1) * (n - k)) * M q n k) := by
  sorry

end OMA.S_oeis_a355401
