import Mathlib

/-!
# OEIS A358153: a square-spiral Enots Wolley sequence

Source: https://oeis.org/A358153
Credit: Sudharsan Rajendiran

A358153 is the lexicographically earliest infinite sequence of distinct positive integers on a
square spiral such that each number shares a factor with its four orthogonally nearest neighbors
but shares no factor with its four diagonal next-nearest neighbors. Like A336957, it is
conjectured that all nonprime powers eventually appear. We read nonprime power as a number
greater than 1 that is not a prime power (1 can never appear, as it shares no factor with any
number).

Conventions: f i stands for a(i+1) (offset 1), placed at cell pos i of the spiral (a(1) at the
center). Valid f says f is a whole infinite sequence with all the required properties (shares a
factor means gcd > 1). The lexicographically earliest such sequence a is characterized by
IsLexEarliest: each term is the least value v such that some valid sequence agrees with a
before that index and takes the value v there. The spiral runs east, south, west, north with run
lengths 1, 1, 2, 2, 3, 3, ...; the orientation does not affect the neighbor relations.
-/

namespace OMA.S_oeis_a358153

/-- The direction of the `r`-th run of the spiral: east, south, west, north, cyclically. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, -1) else if r % 4 = 2 then (-1, 0) else (0, 1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell of the `k`-th term of the spiral (counting from `0`). -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- Orthogonally nearest neighbors (N, S, E or W). -/
def Orth (p q : ℤ × ℤ) : Prop := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

/-- Diagonal next-nearest neighbors. -/
def Diag (p q : ℤ × ℤ) : Prop := (p.1 - q.1).natAbs = 1 ∧ (p.2 - q.2).natAbs = 1

/-- An infinite sequence of distinct positive integers on the spiral with the neighbor rules. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ i, 0 < f i) ∧ Function.Injective f ∧
  (∀ i j, Orth (pos i) (pos j) → 1 < Nat.gcd (f i) (f j)) ∧
  (∀ i j, Diag (pos i) (pos j) → Nat.gcd (f i) (f j) = 1)

/-- `a` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  ∀ n, a n = sInf {v : ℕ | ∃ f, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = v}

theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a →
    ∀ m : ℕ, 1 < m → ¬ IsPrimePow m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a358153
