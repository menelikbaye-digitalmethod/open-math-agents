import Mathlib

/-!
# A332954: Triangle read by rows: T(n,k) is the number of permutations sigma of [n] such that sigma(j)/(j+k) > sigma(j+1)/(j+k+1) for 1 <= j <= n-1

Source: https://oeis.org/A332954
Credit: @timlantin

The entry (Seiichi Manyama, Mar 04 2020, offset 0, a triangle `0 <= k <= n` read by rows)
defines `T(n,k)` as the number of permutations sigma of `[n] = {1, ..., n}` such that
`sigma(j)/(j+k) > sigma(j+1)/(j+k+1)` for `1 <= j <= n-1`. Its comment section has the line

  Conjecture: T(2*n+4,n) = A052955(n+2). This is true for n <= 10.

A052955 (https://oeis.org/A052955, offset 0) is defined by its name line
`a(2n) = 2*2^n - 1, a(2n+1) = 3*2^n - 1`; it begins 1, 2, 3, 5, 7, 11, 15, 23, 31, 47.

Translation.
* A permutation of `[N]` is `s : Equiv.Perm (Fin N)`, with positions and values shifted to start
  at 0: the source's `sigma(j)` for `1 <= j <= N` is `(s ⟨j-1, _⟩ : ℕ) + 1`. With `i = j - 1`,
  the range `1 <= j <= N-1` becomes `i + 1 < N`, and `j + k = i + 1 + k`.
* The denominators `j+k` and `j+k+1` are positive, so the inequality between the two fractions
  `sigma(j)/(j+k) > sigma(j+1)/(j+k+1)` is the same as the inequality between natural numbers
  `sigma(j+1) * (j+k) < sigma(j) * (j+k+1)`, which is how it is stated below.
* `A052955` is defined by the two cases of its name line (`n / 2` is the floor; the natural
  number subtraction never truncates because `2 * 2^m >= 1` and `3 * 2^m >= 1`).

Range. The triangle has offset 0 and the conjecture carries no restriction, so the statement is
for all `n >= 0`; then `0 <= n <= 2*n+4`, so `T(2*n+4,n)` is an entry of the triangle.
Check against the data of the entry: this `T` gives the rows `1; 1,1; 1,1,1; 2,1,1,1; 3,2,1,1,1;
6,3,2,1,1,1; ...`, and `T(4,0) = 3 = A052955(2)`, `T(6,1) = 5 = A052955(3)`,
`T(8,2) = 7 = A052955(4)`.
-/

namespace OMA.S_oeis_a332954

/-- `T(N,k)` of A332954: the number of permutations `sigma` of `[N]` such that
`sigma(j)/(j+k) > sigma(j+1)/(j+k+1)` for `1 <= j <= N-1`. Here `i = j - 1`,
`sigma(j) = (s ⟨i, _⟩ : ℕ) + 1`, `sigma(j+1) = (s ⟨i+1, _⟩ : ℕ) + 1`, and the inequality is
cross-multiplied: `sigma(j+1) * (j+k) < sigma(j) * (j+k+1)`. -/
noncomputable def T (N k : ℕ) : ℕ :=
  Set.ncard {s : Equiv.Perm (Fin N) | ∀ (i : ℕ) (h : i + 1 < N),
    ((s ⟨i + 1, h⟩ : ℕ) + 1) * (i + 1 + k) <
      ((s ⟨i, Nat.lt_of_succ_lt h⟩ : ℕ) + 1) * (i + 1 + k + 1)}

/-- A052955: `a(2n) = 2*2^n - 1`, `a(2n+1) = 3*2^n - 1` (offset 0). -/
def A052955 (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 * 2 ^ (n / 2) - 1 else 3 * 2 ^ (n / 2) - 1

theorem main : ∀ n : ℕ, T (2 * n + 4) n = A052955 (n + 2) := by
  sorry

end OMA.S_oeis_a332954
