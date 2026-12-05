import Mathlib

/-!
# OEIS A257112: a coprime spiral with distance-2 and knight-move conditions

Source: https://oeis.org/A257112
Credit: Sudharsan Rajendiran

Numbers are written along a clockwise square spiral (position 1 at the origin, position 2 to its east,
position 3 south of position 2, and so on). The initial terms are `a(1) = 1, a(2) = 2, a(4) = 4,
a(6) = 6, a(8) = 8, a(11) = 3, a(15) = 5, a(19) = 7, a(23) = 9`. Every other position, in order,
receives the smallest positive integer that has not appeared yet (and is not one of the initial
terms) such that it is coprime to each of its N, S, E, W neighbors, shares a factor with each of its
N, S, E, W neighbors at distance 2, and is not strictly connected to any number a knight move away.
Two numbers are strictly connected when the set of prime divisors of one is a subset of that of the
other. Vladimir Shevelev conjectured (May 2015) that the sequence is a permutation of the positive
integers.

Conventions:
* Index `k` (from `0`) stands for position `k + 1`; `pos k` is its cell (east, south, west, north
  runs of lengths 1, 1, 2, 2, 3, 3, ...).
* When a position is filled, the conditions are checked against every cell already holding a number:
  the earlier positions and the initial terms (including those at later positions). This reading
  reproduces all OEIS terms.
* Strict connection is applied only to numbers greater than `1`: under the literal reading the empty
  prime divisor set of `1` is a subset of every set, so no number could be a knight move from `a(1) = 1`,
  contradicting `a(10) = 14`. With this reading the definition reproduces the 69 listed terms.
* The conjecture (a permutation of the positive integers) is stated as: the terms are distinct and
  every positive integer occurs.
-/

namespace OMA.S_oeis_a257112

/-- The direction of the `r`-th run of the spiral: east, south, west, north, cyclically. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, -1) else if r % 4 = 2 then (-1, 0) else (0, 1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell of index `k` (position `k + 1`) of the spiral. -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- The initial term at index `k`, or `0` if index `k` holds no initial term. -/
def initVal (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 2 else if k = 3 then 4 else if k = 5 then 6 else
  if k = 7 then 8 else if k = 10 then 3 else if k = 14 then 5 else if k = 18 then 7 else
  if k = 22 then 9 else 0

/-- Two numbers greater than `1` are strictly connected when the prime divisor set of one is a
subset of that of the other. -/
def StrictConn (a b : ℕ) : Prop :=
  1 < a ∧ 1 < b ∧ (a.primeFactors ⊆ b.primeFactors ∨ b.primeFactors ⊆ a.primeFactors)

/-- The number at index `j` when the list `L` holds the terms of indices `0, ..., L.length - 1`. -/
def val (L : List ℕ) (j : ℕ) : ℕ :=
  if j < L.length then L.getD j 0 else initVal j

/-- The conditions for placing `m` at index `k = L.length`, checked against all occupied cells. -/
def Ok (L : List ℕ) (m : ℕ) : Prop :=
  ∀ j : ℕ, j ≠ L.length → (j < L.length ∨ initVal j ≠ 0) →
    let d := pos j - pos L.length
    ((d.1.natAbs + d.2.natAbs = 1) → Nat.Coprime m (val L j)) ∧
    ((d.1.natAbs = 2 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2.natAbs = 2) → ¬ Nat.Coprime m (val L j)) ∧
    ((d.1.natAbs = 1 ∧ d.2.natAbs = 2) ∨ (d.1.natAbs = 2 ∧ d.2.natAbs = 1) →
      ¬ StrictConn m (val L j))

/-- The term at index `L.length`, given the earlier terms `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  if initVal L.length ≠ 0 then initVal L.length else
    sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ (∀ j : ℕ, initVal j ≠ m) ∧ Ok L m}

/-- The list of the first `n` terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | n + 1 => tab n ++ [next (tab n)]

/-- A257112(n) for `n ≥ 1` (index `n - 1`). -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main : (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a257112
