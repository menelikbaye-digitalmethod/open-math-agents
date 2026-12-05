import Mathlib

/-!
# A353077: lexicographically earliest perfect difference sets modulo n*(n-1)+1

Source: https://oeis.org/A353077

A353077 is the triangle read by rows whose `n`-th row is the lexicographically earliest solution
for `n` integers in `0..p-1` whose `n*(n-1)` differences are congruent to `1..p-1` (mod `p`),
where `p = n*(n-1)+1`; if no solution exists, the `n`-th row consists of `n` copies of `-1`.
For example row 4 is `[0, 1, 3, 9]` (`p = 13`), and rows 7, 11, 13, 15, 16 consist of `-1`'s.

Comment from Martin Becker, May 18 2025: "Rows k with k-1 not a prime power are precisely the rows
with -1 values for k <= 2*10^10. Cf. the Gordon (2020) link." This is the cyclic case of the
prime power conjecture for planar difference sets (D. Gordon, *On difference sets with small
lambda*, arXiv:2007.07292). The entry reports it as verified for `k ≤ 2*10^10`; the open problem is
the same statement for every `k`, which is what is stated below.

Formalization notes.
* A row is a solution when its `n` residues modulo `p` have their `n*(n-1)` differences
  `a_i - a_j` (`i ≠ j`) congruent to `1, …, p-1`, i.e. every nonzero residue modulo `p` occurs
  exactly once as such a difference. The residues are then automatically distinct (a repeated
  value would give the difference `0`), so a solution is a set `S` of `n` elements of `ZMod p`
  in which every nonzero `d : ZMod p` is `x - y` for exactly one ordered pair `(x, y)` of
  distinct elements of `S`. Lexicographic minimality is irrelevant to whether a row is `-1`.
* "k-1 is a prime power" uses Mathlib's `IsPrimePow` (`q ^ m` with `q` prime and `m ≥ 1`).
  The statement is taken for `k ≥ 3`: rows 1 and 2 (`[0]` and `[0, 1]`, with `k-1 = 0` and `1`)
  are degenerate, and with the convention `1 = q^0` row 2 agrees with the comment while row 1
  (where `k-1 = 0`) is outside any reading of it. Every row `k ≥ 3` is covered.
-/

namespace OMA.S_oeis_a353077

/-- The `n`-th row of A353077 is not `-1`'s: there are `n` residues modulo `p = n*(n-1)+1`
whose `n*(n-1)` ordered differences are congruent to `1, …, p-1`, each exactly once. -/
def HasSolution (n : ℕ) : Prop :=
  ∃ S : Finset (ZMod (n * (n - 1) + 1)), S.card = n ∧
    ∀ d : ZMod (n * (n - 1) + 1), d ≠ 0 →
      (S.offDiag.filter (fun q => q.1 - q.2 = d)).card = 1

/-- Becker's comment as a conjecture for all rows: for `k ≥ 3`, row `k` of A353077 consists of
`-1` values if and only if `k - 1` is not a prime power. -/
theorem main :
    ∀ k : ℕ, 3 ≤ k → (¬ HasSolution k ↔ ¬ IsPrimePow (k - 1)) := by
  sorry

end OMA.S_oeis_a353077
