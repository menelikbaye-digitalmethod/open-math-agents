import Mathlib

/-!
# OEIS A342594: first occurrences of the width patterns of the symmetric representation of sigma

Source: https://oeis.org/A342594
Credit: Sudharsan Rajendiran

A342594 lists the numbers `n` at which a width pattern (as listed in A342592) of the symmetric
representation of `sigma(n)` occurs for the first time. The width pattern of `n` is obtained from
row `n` of A249223 (the widths of the symmetric representation of `sigma(n)`) by replacing each
contiguous run of identical widths by a single entry; this gives the left half of the pattern,
which is then completed symmetrically (e.g. 3 has pattern `1 0 1`, 6 has `1 2 1`, 60 has
`1 2 3 2 3 2 1`). The entry (Hartmut F. W. Hoft) conjectures: if for some number `n` the symmetric
representation of `sigma(n)` has the width pattern `w`, then infinitely many numbers have that width
pattern `w`. We state: for every `n >= 1`, infinitely many `m >= 1` have the same width pattern as `n`.

Conventions: row `n` of A249223 has length `r(n) = floor((sqrt(8n+1) - 1)/2)` (computed as
`(Nat.sqrt (8n+1) - 1)/2`) and entries `T(n,k) = Sum_{j=1..k} (-1)^(j+1) A237048(n,j)`, where
A237048(n,j) is 1 if `j` divides `n` (for odd `j`), resp. if `j` divides `n - j/2` (for even `j`),
and 0 otherwise. Collapsing runs is `List.destutter (· ≠ ·)`; the full pattern of a collapsed half
`c` is `c ++ c.reverse.tail`. This reproduces the listed rows of A342592 and terms of A342594.
-/

namespace OMA.S_oeis_a342594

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

theorem main : ∀ n : ℕ, 1 ≤ n → Set.Infinite {m : ℕ | 1 ≤ m ∧ pattern m = pattern n} := by
  sorry

end OMA.S_oeis_a342594
