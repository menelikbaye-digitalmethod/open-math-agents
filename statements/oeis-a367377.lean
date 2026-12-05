import Mathlib

/-!
# OEIS A367377: least numbers instantiating repeated unimodal width patterns

Source: https://oeis.org/A367377
Credit: Sudharsan Rajendiran

T(n, k) (n, k >= 1) is the least number whose symmetric representation of sigma has the width
pattern `1, 2, ..., n, ..., 2, 1` repeated `k` times, consecutive copies separated by one width `0`.
The entry (Hartmut F. W. Hoft) states three conjectures, stated here as a conjunction:
1. None of the rows and columns are increasing (as functions of `k`, resp. `n`).
2. `T(n, p) = T(n, 1) * A151800(2 T(n, 1))^(p-1)` for `n >= 1` and primes `p`, where A151800(m) is the
   least prime greater than `m`.
3. `T(p, q)`, for primes `p` and `q`, is a record for its upper left hand rectangle in the table:
   `T(i, j) <= T(p, q)` for all `1 <= i <= p`, `1 <= j <= q`.

Conventions: the width pattern of `m` is as in A342592 (and our statement for A342594): row `m`
of A249223 (left half of the widths), with runs of equal widths collapsed by `List.destutter (· ≠ ·)`
and completed symmetrically as `c ++ c.reverse.tail`. Here `rowLen m = (Nat.sqrt (8m+1) - 1)/2`
and A249223(m, k) is the alternating partial sum of row `m` of A237048. The target pattern is
`List.intercalate [0]` of `k` copies of `1, 2, ..., n, ..., 2, 1`. `T n k` is the least `m >= 1` with
that pattern (the comments show such `m` exist). For distinct `(n, k)` the patterns differ, so
the values of `T` are distinct and increasing means strictly increasing. This definition reproduces
all 24 entries of the table in the entry (and their minimality was checked for values up to 15000).
-/

namespace OMA.S_oeis_a367377

/-- The length of row `n` of A237048 and A249223. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A237048(n, j). -/
def A237048 (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if j ∣ n then 1 else 0) else (if j ∣ n - j / 2 then 1 else 0)

/-- A249223(n, k): the partial alternating sum of row `n` of A237048. -/
def W (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * A237048 n j

/-- Row `n` of A249223: the widths of the symmetric representation of `sigma(n)` (left half). -/
def widths (n : ℕ) : List ℤ := (List.range (rowLen n)).map fun i => W n (i + 1)

/-- The width pattern of `n` (a row of A342592). -/
def pattern (n : ℕ) : List ℤ :=
  (widths n).destutter (· ≠ ·) ++ ((widths n).destutter (· ≠ ·)).reverse.tail

/-- The unimodal pattern `1, 2, ..., n, ..., 2, 1`. -/
def unimodal (n : ℕ) : List ℤ :=
  (List.range n).map (fun i => (i : ℤ) + 1) ++ ((List.range (n - 1)).reverse.map fun i => (i : ℤ) + 1)

/-- The unimodal pattern of width `n` repeated `k` times, separated by single widths `0`. -/
def target (n k : ℕ) : List ℤ := List.intercalate [0] (List.replicate k (unimodal n))

/-- T(n, k): the least number whose width pattern is `target n k`. -/
noncomputable def T (n k : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ pattern m = target n k}

/-- A151800(m): the least prime greater than `m`. -/
noncomputable def nextPrime (m : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ m < p}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ¬ StrictMono (fun k : ℕ => T n (k + 1))) ∧
    (∀ k : ℕ, 1 ≤ k → ¬ StrictMono (fun n : ℕ => T (n + 1) k)) ∧
    (∀ n p : ℕ, 1 ≤ n → p.Prime → T n p = T n 1 * nextPrime (2 * T n 1) ^ (p - 1)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → ∀ i j : ℕ, 1 ≤ i → i ≤ p → 1 ≤ j → j ≤ q → T i j ≤ T p q) := by
  sorry

end OMA.S_oeis_a367377
