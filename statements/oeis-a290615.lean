import Mathlib

/-!
# OEIS A290615: maximal independent vertex sets in the triangular honeycomb bishop graph

Source: https://oeis.org/A290615
Credit: Sudharsan Rajendiran

A290615(n) (offset 1) is the number of maximal independent vertex sets in the n-triangular
honeycomb bishop graph. Mikhail Kurkov conjectured (Sep 2021) that `a(n) = Sum_{k=0..2^(n-1)-1} b(k)`
for `n > 0`, where `b(0) = b(1) = 1`, and for `n > 0`, `b(2n+1) = b(n - 2^f(n))` and
`b(2n) = b(n) + b(2n - 2^f(n))` with `f(n)` = A007814(n) the 2-adic valuation of `n`; and also that
`b((4^n - 1)/3) = (floor((n+1)/2)!)^3`. We state both claims as a conjunction, the second for all
`n ≥ 0`.

Conventions: we use the equivalent description given in the entry (Andrew Howroyd): `a(n)` is the
number of arrangements of non-attacking rooks on an `n X n` right triangular board with every square
controlled by at least one rook. The board is the set of cells `(i, j) : Fin n × Fin n` with
`j ≤ i`; rooks are non-attacking when no two share a row or a column, and a square is controlled
when some rook lies in its row or its column (including the square itself). The sequence `b` is
given by its defining recurrences: the statement holds for every `b : ℕ → ℕ` satisfying them (such a
`b` is unique). Natural-number subtraction is exact here since `2^f(n) ≤ n`.
-/

namespace OMA.S_oeis_a290615

/-- The `n X n` right triangular board. -/
def board (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.2 ≤ p.1

/-- `S` is a non-attacking rook arrangement on the board controlling every square. -/
def IsMaxRooks (n : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  S ⊆ board n ∧ (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    ∀ p ∈ board n, ∃ q ∈ S, q.1 = p.1 ∨ q.2 = p.2

/-- A290615(n): the number of such rook arrangements (equivalently, maximal independent vertex
sets of the n-triangular honeycomb bishop graph). -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {S : Finset (Fin n × Fin n) | IsMaxRooks n S}

theorem main : ∀ b : ℕ → ℕ, b 0 = 1 → b 1 = 1 →
    (∀ n : ℕ, 0 < n → b (2 * n + 1) = b (n - 2 ^ padicValNat 2 n)) →
    (∀ n : ℕ, 0 < n → b (2 * n) = b n + b (2 * n - 2 ^ padicValNat 2 n)) →
    (∀ n : ℕ, 0 < n → a n = ∑ k ∈ Finset.range (2 ^ (n - 1)), b k) ∧
      (∀ n : ℕ, b ((4 ^ n - 1) / 3) = (Nat.factorial ((n + 1) / 2)) ^ 3) := by
  sorry

end OMA.S_oeis_a290615
