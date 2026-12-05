import Mathlib

/-!
# OEIS A360377: Infinitely many primes in each primitive Wythoff row

Source: https://oeis.org/A360377

Sources: https://oeis.org/A035513 and https://oeis.org/A332938

Rows are one-based. The zero-based column parameter corresponds to
k = column + 1 in the source formula. Primitivity requires each
pair of consecutive entries in the row to be coprime.
-/

namespace OMA.S_oeis_a360377

noncomputable def entry (row column : ℕ) : ℕ :=
  Nat.fib (column + 2) * ⌊(row : ℝ) * ((1 + Real.sqrt 5) / 2)⌋₊ +
    (row - 1) * Nat.fib (column + 1)

def IsPrimitive (row : ℕ) : Prop :=
  ∀ column : ℕ, (entry row column).Coprime (entry row (column + 1))

theorem main :
    ∀ row : ℕ, 0 < row → IsPrimitive row →
      {column : ℕ | (entry row column).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a360377
