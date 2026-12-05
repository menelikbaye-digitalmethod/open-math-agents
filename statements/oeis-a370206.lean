import Mathlib

/-!
# OEIS A370206: SRS(j) consists of two copies of width pattern 121 separated by 0

Source: https://oeis.org/A370206
Credit: Sudharsan Rajendiran

A370206 lists the numbers `j` whose symmetric representation of `sigma(j)` (SRS) consists of two
copies of the unimodal width pattern `1 2 1` separated by `0`, i.e. whose width pattern is
`1 2 1 0 1 2 1`. Hartmut F. W. Hoft conjectured (Feb 2024) that the subsequence of numbers `m`
of A370206 whose two parts of SRS(m) meet at the diagonal is infinite (examples: 78, 820, 4656).

Conventions: the width pattern is as in A342592: row `n` of A249223 has length
`r(n) = floor((sqrt(8n+1) - 1)/2)` and entries `T(n,k) = Sum_{j=1..k} (-1)^(j+1) A237048(n,j)`,
where A237048(n,j) is 1 if `j` divides `n` (odd `j`), resp. if `j` divides `n - j/2` (even `j`),
and 0 otherwise; collapsing runs of equal widths gives the left half `c` of the pattern, and the
full pattern is `c ++ c.reverse.tail`. Two parts of SRS(n) meet at the diagonal exactly when `n`
is in A298856 (as stated and proved there): `n` is a triangular number and
`A240542(n) = A240542(n-1)`, where `A240542(n) = Sum_{k=1..r(n)} (-1)^(k+1) A235791(n,k)` and
`A235791(n,k) = ceiling((n+1)/k - (k+1)/2)`. These definitions reproduce the data of A240542,
A298856 and A370206, and the examples 78, 820, 4656.
-/

namespace OMA.S_oeis_a370206

/-- The length of row `n` of A237048 and A249223. -/
def rowLen (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

/-- A237048(n, j). -/
def A237048 (n j : ℕ) : ℤ :=
  if j % 2 = 1 then (if j ∣ n then 1 else 0) else (if j ∣ n - j / 2 then 1 else 0)

/-- A249223(n, k): the partial alternating sum of row `n` of A237048. -/
def T (n k : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 k, (-1) ^ (j + 1) * A237048 n j

/-- Row `n` of A249223: the widths of the symmetric representation of `sigma(n)` (left half). -/
def widths (n : ℕ) : List ℤ := (List.range (rowLen n)).map fun i => T n (i + 1)

/-- The width pattern of `n` (a row of A342592). -/
def pattern (n : ℕ) : List ℤ :=
  (widths n).destutter (· ≠ ·) ++ ((widths n).destutter (· ≠ ·)).reverse.tail

/-- A235791(n, k) = ceiling((n+1)/k - (k+1)/2). -/
def A235791 (n k : ℕ) : ℤ := ⌈((n : ℚ) + 1) / k - ((k : ℚ) + 1) / 2⌉

/-- A240542(n): the alternating sum of row `n` of A235791. -/
def A240542 (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 (rowLen n), (-1) ^ (k + 1) * A235791 n k

/-- Two parts of SRS(n) meet at the diagonal (membership in A298856). -/
def MeetsAtDiagonal (n : ℕ) : Prop :=
  1 ≤ n ∧ (∃ t : ℕ, n = t * (t + 1) / 2) ∧ A240542 n = A240542 (n - 1)

/-- Infinitely many terms of A370206 have the two parts of their SRS meeting at the diagonal. -/
theorem main : Set.Infinite {m : ℕ | pattern m = [1, 2, 1, 0, 1, 2, 1] ∧ MeetsAtDiagonal m} := by
  sorry

end OMA.S_oeis_a370206
