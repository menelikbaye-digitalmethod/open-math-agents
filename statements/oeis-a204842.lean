import Mathlib

/-!
# A204842: Triangle by rows relating to A081696.

Source: https://oeis.org/A204842
Credit: @timlantin

The entry defines the triangle by: "n-th row of the triangle is the top row of M^n, where M is
the following infinite square production matrix:

  1, 2, 0, 0, 0, 0, ...
  1, 1, 1, 0, 0, 0, ...
  1, 1, 1, 1, 0, 0, ...
  1, 1, 1, 1, 1, 0, ...
  1, 1, 1, 1, 1, 1, ..."

(rows and columns indexed from 0: row 0 is `1, 2, 0, 0, ...` and row `i >= 1` is `i + 2` ones
followed by zeros), with offset 0, so `T(n,k)` is defined for `0 <= k <= n`. Its formula section
has the line

  Conjecture: T(n,1) = 2*A109262(n). T(n,2)=2*A109263(n). - R. J. Mathar, Jul 21 2015

The power of the infinite matrix. The Maple program of the entry (by the author of the
conjecture) computes `T(n,k)` as the entry in row 0, column `k` of the `n`-th power of the
leading `(n+1) x (n+1)` block of `M`; that is the definition used here. (Row `i` of `M` is
supported on the columns `<= i + 1`, so the top row of the `n`-th power of the infinite matrix is
supported on the columns `<= n` and is the same as the one computed from this block.)

A109262 (offset 0: 0, 1, 2, 6, 19, 63, 215, ...) and A109263 (offset 0: 0, 0, 1, 3, 10, 34,
118, ...) are defined by the formulas of their entries,

  A109262(n) = Sum_{k=0..n} (k/(2*n-k))*binomial(2*n-k, n-k)*Fibonacci(k),
  A109263(n) = Sum_{k=0..n} (k/(2n-k))*binomial(2n-k, n-k)*(F(k-1)-0^k),

taken in `ℚ` (the terms are integers, the ballot numbers times Fibonacci numbers). In the second
one `F(-1) = 1` and `0^0 = 1`, so the factor `F(k-1) - 0^k` is `0` at `k = 0`; the term `k = 0`
has the factor `k = 0` in any case. At `n = 0` the only term is `k = 0`, where `k/(2*n-k)` is
`0/0`; it is `0` in Lean, which gives `A109262(0) = A109263(0) = 0` as in the data.

Ranges. `T(n,1)` is defined for `n >= 1` and `T(n,2)` for `n >= 2` (rows `0 <= k <= n`), and the
offsets of the three entries agree with the data as stated: column 1 is 2, 4, 12, 38, 126, ...
for `n = 1, 2, ...`, twice `A109262(1), A109262(2), ... = 1, 2, 6, 19, 63, ...`, and column 2 is
2, 6, 20, 68, 236, ... for `n = 2, 3, ...`, twice `A109263(2), A109263(3), ... = 1, 3, 10, 34,
118, ...`. So the conjecture is stated for all `n >= 1` and all `n >= 2` respectively.
-/

namespace OMA.S_oeis_a204842

/-- The production matrix `M`, rows and columns indexed from 0: row 0 is `1, 2, 0, 0, ...`, and
row `i >= 1` has ones in the columns `0, ..., i + 1` and zeros after them. -/
def M (i j : ℕ) : ℤ :=
  if i = 0 then (if j = 0 then 1 else if j = 1 then 2 else 0)
  else (if j ≤ i + 1 then 1 else 0)

/-- `T(n,k)`, for `0 <= k <= n`: the entry in row 0, column `k` of the `n`-th power of the
leading `(n+1) x (n+1)` block of `M` (the Maple program of the entry). -/
def T (n : ℕ) (k : Fin (n + 1)) : ℤ :=
  ((Matrix.of fun i j : Fin (n + 1) => M i j) ^ n) 0 k

/-- A109262, offset 0: `Sum_{k=0..n} (k/(2*n-k))*binomial(2*n-k, n-k)*Fibonacci(k)`. -/
def A109262 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    ((k : ℚ) / (2 * (n : ℚ) - (k : ℚ))) * (Nat.choose (2 * n - k) (n - k) : ℚ) * (Nat.fib k : ℚ)

/-- `F(k-1)` for `k >= 0`, with `F(-1) = 1`. -/
def fibPred (k : ℕ) : ℚ :=
  if k = 0 then 1 else (Nat.fib (k - 1) : ℚ)

/-- A109263, offset 0: `Sum_{k=0..n} (k/(2n-k))*binomial(2n-k, n-k)*(F(k-1)-0^k)`. -/
def A109263 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    ((k : ℚ) / (2 * (n : ℚ) - (k : ℚ))) * (Nat.choose (2 * n - k) (n - k) : ℚ) *
      (fibPred k - (0 : ℚ) ^ k)

theorem main :
    (∀ n : ℕ, ∀ h : 1 ≤ n, (T n ⟨1, by omega⟩ : ℚ) = 2 * A109262 n) ∧
    (∀ n : ℕ, ∀ h : 2 ≤ n, (T n ⟨2, by omega⟩ : ℚ) = 2 * A109263 n) := by
  sorry

end OMA.S_oeis_a204842
