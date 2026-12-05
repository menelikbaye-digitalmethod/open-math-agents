import Mathlib

/-!
# A171462(n) = -n * min_{1 ≤ k ≤ n} A191898(n, k)/k (OEIS A171462)

Source: https://oeis.org/A171462
Credit: @kristianstoyl

A171462 (offset 1; 0, 1, 2, 2, 4, 4, 6, 4, 6, 8, 10, 8, 12, 12, 12, 8, 16, ...): "Number of hands
a bartender needs to have in order to win at the blind bartender's problem with n glasses in a
cycle."

The conjecture (formula section of the entry):
"Conjecture: n > 1: k=1..n: a(n) = -n*min(A191898(n, k)/k). Verified up to n=10000. - Mats
Granvik, Apr 19 2021"

Conventions.
* The sequence is taken by the closed form given in the entry, not by the game: the entry's
  comment "For n greater than 1, the n-th entry is given by n*(1-1/p) where p is largest prime
  dividing n", its formula `a(n) = n - n/A006530(n)` (Antti Karttunen, Jan 03 2024) and all its
  programs (e.g. the Python program `0 if n == 1 else n - n//(primefactors(n)[-1])`). So
  `a 1 = 0` and `a n = n - n / gpf n` for `n ≥ 2`, where `gpf n` is the largest prime factor of
  `n` (the division is exact).
* A191898 is the symmetric square array `T(n, 1) = T(1, k) = 1`,
  `T(n, k) = -Sum_{i=1..k-1} T(n-i, k)` for `n ≥ k ≥ 2`, `T(n, k) = T(k, n)` for `n < k`. The
  definitions `tColAux`, `tCols`, `T` are those of the statement of oeis-a191898 in this
  repository (column `k` is built from the earlier columns by the recurrence).
* The minimum is over `k = 1, ..., n` of the rational numbers `T(n, k)/k`; the statement says
  that this set has a least element `m` and that `a(n) = -n * m`, for every `n > 1`.

Checked with these definitions: `a 1, ..., a 27` are the first 27 terms of the DATA of
A171462; rows 1 to 6 of `T` are
1; 1, -1; 1, 1, -2; 1, -1, 1, -1; 1, 1, 1, 1, -4; 1, -1, -2, -1, 1, 2 and its diagonal starts
1, -1, -2, -1, -4, 2, -6, -1, -2 (A023900), as in A191898; and for `2 ≤ n ≤ 10` the value
`-n * min_k T(n, k)/k` equals `a n`. A separate direct computation of the recurrence confirms the
relation for `2 ≤ n ≤ 200`.
-/

namespace OMA.S_oeis_a171462

/-- Prefix list `[T(0, k), T(1, k), ..., T(n, k)]` for column `k ≥ 2`,
given `init j = T(k, j)` for `1 ≤ j < k`. -/
def tColAux (k : ℕ) (init : ℕ → ℤ) : ℕ → List ℤ
  | 0 => [0]
  | m + 1 =>
    let xs := tColAux k init m
    let val : ℤ :=
      if m + 1 < k then
        init (m + 1)
      else
        -(∑ j ∈ Finset.range (k - 1), xs.getD (m - j) 0)
    xs ++ [val]

/-- List of column functions `[col 0, col 1, ..., col k]` for A191898,
where `col j n = T(n, j)` for `n ≥ 1` and `1 ≤ j ≤ k`. -/
def tCols : ℕ → List (ℕ → ℤ)
  | 0 => [fun _ => 0]
  | 1 => [fun _ => 0, fun _ => 1]
  | k + 2 =>
    let prev := tCols (k + 1)
    let init : ℕ → ℤ := fun j => (prev.getD j (fun _ => 0)) (k + 2)
    let col : ℕ → ℤ := fun n => (tColAux (k + 2) init n).getD n 0
    prev ++ [col]

/-- The symmetric square array `T(n, k)` of OEIS A191898 for `n ≥ 1`, `k ≥ 1`. -/
def T (n k : ℕ) : ℤ :=
  if k ≤ n then
    ((tCols k).getD k (fun _ => 0)) n
  else
    ((tCols n).getD n (fun _ => 0)) k

/-- The largest prime factor of `n` (A006530) for `n ≥ 2`. -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- A171462 by the closed form of the entry: `a 1 = 0` and `a n = n - n / gpf n` for `n ≥ 2`
(offset 1; `a 0 = 0` is a filler value). -/
def a (n : ℕ) : ℕ := if n ≤ 1 then 0 else n - n / gpf n

/-- The conjecture: for `n > 1`, `a(n) = -n * min_{k=1..n} T(n, k)/k`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ m : ℚ,
    IsLeast {q : ℚ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ q = (T n k : ℚ) / k} m ∧
    (a n : ℚ) = -(n : ℚ) * m := by
  sorry

end OMA.S_oeis_a171462
