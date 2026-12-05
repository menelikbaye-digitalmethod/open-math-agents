import Mathlib

/-!
# A325458: Triangle read by rows where T(n,k) is the number of integer partitions of n with largest hook of size k, i.e., with (largest part) + (number of parts) - 1 = k

Source: https://oeis.org/A325458
Credit: @timlantin

The comment section of the entry (Gus Wiseman, May 04 2019) has the line

  Conjectured to be equal to A049597.

and its formula section explains which statement is meant:

  Franklin T. Adams-Watters has conjectured at A049597 that the k-th column gives the
  coefficients of the sum of Gaussian polynomials [k,m] for m = 0..k.

A049597 (Alford Arnold) is, by its name, the

  Triangular array T(n,k) in which k-th column gives coefficients of sum of Gaussian
  polynomials [k,m] for m=0..k.

and the comment of Adams-Watters there (May 27 2008) is

  It appears that T(n-1,k-1) is the number of partitions of n with k objects in the first hook;
  i.e., with (largest part size) + (number of parts) - 1 = k.

Definition of A049597. Its Maple program reads the triangle off column by column:
`T(n,k) = coeff(a(k), q^(n-k))` for `k <= n`, where `a(k) = sum_{r=0..k} [k,r]_q` and
`[k,r]_q = prod_{i=k-r+1..k} (1-q^i) / prod_{j=1..r} (1-q^j)` is the Gaussian polynomial. So
`A049597(n,k)` is the coefficient of `q^(n-k)` in `sum_{m=0..k} [k,m]_q`, for `0 <= k <= n`
(both offsets 0). Example of the entry: for `k = 4` the five polynomials sum to
`5 + 3q + 4q^2 + 3q^3 + q^4`, which is column 4: `T(4,4) = 5, T(5,4) = 3, T(6,4) = 4, ...`.

The Gaussian polynomials are defined here through their coefficients, by the q-Pascal rule
`[n+1,m+1]_q = [n,m]_q + q^(m+1) [n,m+1]_q` with `[n,0]_q = 1` and `[0,m+1]_q = 0`, which
determines the same polynomials as the product formula.

Offsets. A325458 has offset 0 and is a triangle `0 <= k <= n`; so is A049597. The two data
lines differ by a shift of both indices: A325458 is `1; 0,1; 0,0,2; 0,0,0,3; 0,0,0,1,4; ...`
and A049597 is `1; 0,2; 0,0,3; 0,0,1,4; ...`, so row `n` of A325458 without its leading `0`
is row `n-1` of A049597. (The Java implementation of A325458 in jOEIS is literally
`PrependColumn(A049597, A000007)`.) This is the shift in the comment of Adams-Watters, and the
statement is: `A325458(n,k) = A049597(n-1,k-1)` for all `1 <= k <= n`. The column `k = 0`
(`1, 0, 0, ...`) is outside the conjecture.
-/

namespace OMA.S_oeis_a325458

/-- `A325458(n,k)`: the number of integer partitions of `n` with
(largest part) + (number of parts) - 1 = `k`. For `n = 0` the empty partition has largest part
`0` and no parts, and the truncated subtraction gives `T(0,0) = 1` as in the entry. -/
def A325458 (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter
    fun p => p.parts.sup + Multiset.card p.parts - 1 = k).card

/-- `gaussCoeff n m j`: the coefficient of `q^j` in the Gaussian polynomial `[n,m]_q`, by the
q-Pascal rule `[n+1,m+1]_q = [n,m]_q + q^(m+1) [n,m+1]_q`. -/
def gaussCoeff : ℕ → ℕ → ℕ → ℕ
  | _, 0, j => if j = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | n + 1, m + 1, j =>
      gaussCoeff n m j + if m + 1 ≤ j then gaussCoeff n (m + 1) (j - (m + 1)) else 0

/-- `A049597(n,k)` for `k ≤ n`: the coefficient of `q^(n-k)` in `sum_{m=0..k} [k,m]_q`. -/
def A049597 (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (k + 1), gaussCoeff k m (n - k)

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n → A325458 n k = A049597 (n - 1) (k - 1) := by
  sorry

end OMA.S_oeis_a325458
