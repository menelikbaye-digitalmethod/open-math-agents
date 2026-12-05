import Mathlib

/-!
# A364746: Irregular triangle read by rows T(n,k), n >= 1, 1 <= k <= A002378(n), which is mentioned in the conjecture of A364639

Source: https://oeis.org/A364746 (the other side: https://oeis.org/A364639)

Conjecture (Omar E. Pol, comment section of A364746):
"It is conjectured that 1 together with infinitely many copies of the n-th row gives the n-th
column of the triangle A364639."

This is the conjecture of A364639 ("column k gives 1 together with period A002378(k) repeat S_k,
where S_k is the k-th row of the triangle A364746") read from the A364746 side. A later comment
in A364639 says it is true (Hartmut F. W. Hoft, with a linked proof). The definitions `c`, `A`,
`T`, `S` below are the ones of the merged statement `statements/oeis-a364639.lean`, unchanged.

Conventions and interpretation choices.
* `S n j` is the term of row n of A364746 at position j counted from 0 (0 <= j < n(n+1), that is
  T(n, j+1) in the notation of the entry). It follows the definition in the comments of A364746:
  "Row n has n blocks and every block has n + 1 terms. In the n-th row its m-th block lists
  n - m zeros, 1, m - 1 zeros, and the last term of the block is -1 except in the n-th block, in
  which the last term is zero, with 1 <= m <= n." Here m - 1 = j / (n+1) and the position inside
  the block is j % (n+1).
* A364639(n,k) = A237591(n,k) - A237591(n-1,k) for n >= 1, 1 <= k <= A003056(n), i.e.
  k(k+1)/2 <= n (`T n k`). A237591 is taken through the formula of that entry (Hoft, Apr 07 2014,
  not marked as conjectural): A237591(n,k) = ceiling((n+1)/k - (k+1)/2)
  - ceiling((n+1)/(k+1) - (k+2)/2) (`A n k`, with `c n k` the first ceiling, a ceiling of a
  rational number). Its NAME is a count of partitions into consecutive parts; that definition is
  not formalised here. Entries outside the triangle count as 0; this matters only for the first
  term of each column of A364639, where row n-1 of A237591 has no column k.
* Column n of A364639 starts in row n(n+1)/2. The statement is, for every n >= 1: its first term
  is 1, and the terms after it are infinitely many copies of row n of A364746, i.e.
  A364639(n(n+1)/2 + 1 + i, n) = S(n, i mod n(n+1)) for all i >= 0.

Data checks (all by `#eval`): `S` read by rows reproduces all 100 DATA terms of A364746; `A` read
by rows reproduces all 106 DATA terms of A237591; `T` read by rows reproduces all 100 DATA terms
of A364639.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a364746

/-- A364746, row n, position j counted from 0 (0 ≤ j < n(n+1)). -/
def S (n j : ℕ) : ℤ :=
  if j % (n + 1) + j / (n + 1) + 1 = n then 1
  else if j % (n + 1) = n ∧ j / (n + 1) + 1 < n then -1
  else 0

/-- A235791(n,k) = ceiling((n+1)/k - (k+1)/2). -/
def c (n k : ℕ) : ℤ := ⌈((n : ℚ) + 1) / k - ((k : ℚ) + 1) / 2⌉

/-- A237591(n,k) for 1 ≤ k and k(k+1)/2 ≤ n, and 0 outside the triangle. -/
def A (n k : ℕ) : ℤ := if 1 ≤ k ∧ k * (k + 1) ≤ 2 * n then c n k - c n (k + 1) else 0

/-- A364639(n,k) = A237591(n,k) - A237591(n-1,k). -/
def T (n k : ℕ) : ℤ := A n k - A (n - 1) k

/-- Pol's conjecture: 1 together with infinitely many copies of row n of A364746 gives column n
of A364639 (which starts in row n(n+1)/2). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    T (n * (n + 1) / 2) n = 1 ∧
    ∀ i : ℕ, T (n * (n + 1) / 2 + 1 + i) n = S n (i % (n * (n + 1))) := by
  sorry

end OMA.S_oeis_a364746
