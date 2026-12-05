import Mathlib

/-!
# A354414: smallest positive integer missing from all Lucas sequences with small initial terms

Source: https://oeis.org/A354414
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: `a(n)` is the smallest positive integer which does not occur in any Lucas sequence in which
the first term is at most `n` and the second term is at most the first term.
Data (offset 0): `1, 4, 9, 17, 25, 38, 51, 64, 85, 106, 127, 148, 169, 203, 237, 271, ...`

Here a Lucas sequence is a sequence of positive integers in which every term from the third on is
the sum of the two preceding terms (H. Katsumoto, An Amazing Pattern involving Lucas Sequences,
Crux Mathematicorum 48(5), 2022). For example for `n = 2` the sequences start `1, 1`, `2, 1` and
`2, 2`; they contain `1, 2, 3, 4, 5, 6, 7, 8` but not `9`, so `a(2) = 9`.

Conjecture (M. V. Ramalingam, Jun 01 2026): `a(n) = (n+1)*F(k+2) - F(k)*F(k+1)` where `F(k)` are
the Fibonacci numbers such that `F(k) <= n < F(k+1)`.
-/

namespace OMA.S_oeis_a354414

/-- The sequence with first term `x`, second term `y`, each later term the sum of the two
preceding ones. -/
def luc (x y : ℕ) : ℕ → ℕ
  | 0 => x
  | 1 => y
  | (i + 2) => luc x y i + luc x y (i + 1)

/-- `N` occurs in a Lucas sequence whose first term `x` is at most `n` and whose second term `y`
is positive and at most the first term. -/
def Occurs (n N : ℕ) : Prop :=
  ∃ x y : ℕ, 1 ≤ y ∧ y ≤ x ∧ x ≤ n ∧ ∃ i, luc x y i = N

/-- `a n`: the smallest positive integer that occurs in none of these sequences. -/
noncomputable def a (n : ℕ) : ℕ := sInf {N : ℕ | 0 < N ∧ ¬ Occurs n N}

theorem main : ∀ n k : ℕ, Nat.fib k ≤ n → n < Nat.fib (k + 1) →
    a n = (n + 1) * Nat.fib (k + 2) - Nat.fib k * Nat.fib (k + 1) := by sorry

end OMA.S_oeis_a354414
