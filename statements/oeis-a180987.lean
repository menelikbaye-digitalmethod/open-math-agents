import Mathlib

/-!
# A180987: T(n,k)=number of nXk binary matrices with rows in lexicographically nonincreasing order and columns in lexicographically strictly increasing order

Source: https://oeis.org/A180987
Credit: @timlantin

The entry (R. H. Hardin, offset 1, a table read by antidiagonals) defines `T(n,k)` as the number
of `n X k` binary matrices with rows in lexicographically nonincreasing order and columns in
lexicographically strictly increasing order. Its formula section has the line

  Conjecture: T(n,k) = A180986(n-k+1,k), k<=n. [From R. J. Mathar, Oct 18 2010]

A180986 (https://oeis.org/A180986, same author, offset 1) is the table whose entry `(n,k)` is
the number of `n X k` binary matrices with rows in lexicographically nondecreasing order and
columns in lexicographically nonincreasing order. It is defined here by that definition, not by
a closed form. (A comment by Karl W. Heuer in A180986 shows that this table is the table of
binomial coefficients, `A180986(n,k) = C(n+k,k)`, so the conjecture amounts to
`T(n,k) = C(n+1,k)` for `1 <= k <= n`; the statement below does not use this.)

Conventions, fixed by the examples of the two entries.
* The rows are read from left to right and compared from top to bottom; the columns are read from
  top to bottom and compared from left to right; `0 < 1`. The entry lists

      0 1 1
      0 0 1
      0 0 0

  among the four solutions for `3 X 3`: its rows `011 >= 001 >= 000` do not increase downwards
  and its columns `000 < 100 < 110` increase strictly to the right. Likewise A180986 lists the
  matrix with rows `000 <= 100 <= 110` and columns `011 >= 010 >= 000`.
* A binary matrix is a function `Fin n → Fin k → Bool` (`false` is `0`, `true` is `1`, and
  `false < true`); `M i` is row `i` and `fun i => M i j` is column `j`. `toLex` puts Mathlib's
  lexicographic order on tuples (`Pi.Lex`): `toLex a < toLex b` iff at the first index where
  `a` and `b` differ, `a` has `false` and `b` has `true`.
* `in ... order` is stated for all pairs of rows (columns), which for a linear order is the same
  as stating it for consecutive ones.

Range. Both tables have offset 1 and the line restricts to `k <= n`, so the statement is for
`1 <= k <= n` (then `n-k+1 >= 1`, an index of A180986).
Check against the data: `T(3,3) = 4 = A180986(1,3)`, `T(3,2) = 6 = A180986(2,2)`,
`T(3,1) = 4 = A180986(3,1)`.
-/

namespace OMA.S_oeis_a180987

/-- `T(n,k)` of A180987: the number of `n X k` binary matrices whose rows are in
lexicographically nonincreasing order (from top to bottom) and whose columns are in
lexicographically strictly increasing order (from left to right). -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {M : Fin n → Fin k → Bool |
    (∀ i i' : Fin n, i < i' → toLex (M i') ≤ toLex (M i)) ∧
    (∀ j j' : Fin k, j < j' → toLex (fun i => M i j) < toLex (fun i => M i j'))}

/-- `A180986(n,k)`: the number of `n X k` binary matrices whose rows are in lexicographically
nondecreasing order (from top to bottom) and whose columns are in lexicographically
nonincreasing order (from left to right). -/
noncomputable def A180986 (n k : ℕ) : ℕ :=
  Set.ncard {M : Fin n → Fin k → Bool |
    (∀ i i' : Fin n, i < i' → toLex (M i) ≤ toLex (M i')) ∧
    (∀ j j' : Fin k, j < j' → toLex (fun i => M i j') ≤ toLex (fun i => M i j))}

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n → T n k = A180986 (n - k + 1) k := by
  sorry

end OMA.S_oeis_a180987
