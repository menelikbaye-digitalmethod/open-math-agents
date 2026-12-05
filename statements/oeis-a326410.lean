import Mathlib

/-!
# OEIS A326410: Minesweeper sequence on the square spiral of positive integers

Source: https://oeis.org/A326410
Credit: @max-otc

Integers 1, 2, 3, ... are placed on a square spiral with 1 at the center. Each prime n gets a(n) = -1, and each nonprime n gets the number of primes among its 8 surrounding cells (king-move adjacency).
Conventions: offset 1; the spiral goes right, up, left, down with leg lengths 1,1,2,2,3,3,...; the sequence is invariant under reflecting the spiral, so the orientation is irrelevant.
Claim (conjecture): the set of n with a(n) = 4 is unbounded.
-/

namespace OMA.S_oeis_a326410

/-- Direction index (mod 4) of the step from k to k+1: 0 right, 1 up, 2 left, 3 down.
Leg ends are at the numbers floor((j+1)^2/4), j ≥ 1. -/
def dir (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => 1 ≤ j ∧ (j + 1) ^ 2 / 4 < k)).card % 4

/-- Displacement vector of the step from k to k+1. -/
def dirvec (k : ℕ) : ℤ × ℤ :=
  match dir k with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- Grid position of the integer n on the spiral, with 1 at the origin. -/
def pos (n : ℕ) : ℤ × ℤ :=
  (∑ k ∈ Finset.Ico 1 n, (dirvec k).1, ∑ k ∈ Finset.Ico 1 n, (dirvec k).2)

/-- Two distinct numbers occupy adjacent cells (including diagonals). -/
def adj (m n : ℕ) : Prop :=
  m ≠ n ∧ |(pos m).1 - (pos n).1| ≤ 1 ∧ |(pos m).2 - (pos n).2| ≤ 1

instance (m n : ℕ) : Decidable (adj m n) := by unfold adj; infer_instance

/-- A326410: -1 on primes, otherwise the number of primes in adjacent cells. -/
def a (n : ℕ) : ℤ :=
  if n.Prime then -1
  else (((Finset.range (4 * n + 10)).filter (fun m => 1 ≤ m ∧ m.Prime ∧ adj m n)).card : ℤ)

theorem main : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ a n = 4 := by
  sorry

end OMA.S_oeis_a326410
