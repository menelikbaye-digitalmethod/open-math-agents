import Mathlib

/-!
# OEIS A252593: Number of ways to place 8 nonattacking queens on an n X n board

Source: https://oeis.org/A252593
Credit: Sudharsan Rajendiran

A252593(n) is the number of ways to place 8 nonattacking queens on an `n × n` board. Vaclav
Kotesovec (Dec 2014, Non-attacking chess pieces, p. 19) conjectured that the recurrence order is 477.

Reading: the recurrence order is the least `d` such that the sequence satisfies a linear
recurrence with constant coefficients `a(n) = Sum_{i=1..d} c_i a(n-i)` for all sufficiently large
`n` (equivalently, the degree of the reduced denominator of its rational generating function;
the counts are a quasi-polynomial in `n`, so some such recurrence exists). We state that this least
order is exactly 477.

Conventions: cells are `Fin n × Fin n`; a placement is a set of 8 distinct cells, no two in the
same row, column, diagonal (`i - j` constant) or antidiagonal (`i + j` constant). Coefficients
`c_i` are rational. Offset 1; the definition also gives `a(0) = 0`, which is irrelevant to an
eventual recurrence. The definition reproduces the listed terms for `n ≤ 9` (checked numerically).
-/

namespace OMA.S_oeis_a252593

/-- Two distinct cells do not attack each other as queens. -/
abbrev NonAttacking {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ ((p.1 : ℤ) - p.2 ≠ (q.1 : ℤ) - q.2) ∧ ((p.1 : ℤ) + p.2 ≠ (q.1 : ℤ) + q.2)

/-- A252593(n): the number of ways to place 8 nonattacking queens on an `n × n` board. -/
def a (n : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n × Fin n)).powersetCard 8).filter
    (fun s => ∀ p ∈ s, ∀ q ∈ s, p ≠ q → NonAttacking p q)).card

theorem main :
    IsLeast {d : ℕ | ∃ (c : ℕ → ℚ) (N : ℕ), ∀ n : ℕ, N ≤ n → d ≤ n →
      (a n : ℚ) = ∑ i ∈ Finset.Icc 1 d, c i * (a (n - i) : ℚ)} 477 := by
  sorry

end OMA.S_oeis_a252593
