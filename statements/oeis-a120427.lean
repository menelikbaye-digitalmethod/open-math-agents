import Mathlib

/-!
# A120427: For each y >= 1 there are only finitely many values of x >= 1 such that x-y and x+y
are both squares; list all such pairs (x,y) with gcd(x,y) = 1 ordered by values of y; sequence
gives y values.

Source: https://oeis.org/A120427
Credit: @xor2k

Lothar Selle (Jun 19 2022), in the comments of A120427:
  Conjecture: lim_{n->oo} a(n)/n = 1/Pi.

THE CONJECTURE IS FALSE: in fact a(n)/n tends to 0 (the number of listed pairs with y <= N grows
like (N/Pi^2) log N); the proof file proves the negation of `main`.

Conventions:
* `P` is the set of pairs (x, y) of positive integers with gcd(x, y) = 1 such that x - y and
  x + y are both squares (x - y taken in ℤ, so x - y < 0 is not a square; 0 = 0^2 counts as a
  square but never occurs). By the entry's name, for each y only finitely many x occur.
* The sequence lists the y values of all pairs of `P`, ordered by y, one term per pair (the DATA
  repeats 12, 20, 60, ... accordingly). Hence, with `C N` the number of pairs of `P` with y ≤ N,
  a(n) (offset 1) is the least y with n ≤ C y.
* The limit is stated with real division, as `Tendsto (fun n => a n / n) atTop (𝓝 (1 / π))`.

Numerical check: a Python copy of the definition gives 4, 8, 12, 12, 16, 20, 20, 24, 24, 28, 28,
32, 36, 36, 40, 40, 44, 44, 48, 48, ...; compared with DATA: identical for all 64 terms.
-/

namespace OMA.S_oeis_a120427

open Filter Topology Real

/-- Pairs (x, y), x, y ≥ 1, gcd(x, y) = 1, with x - y and x + y both squares. -/
def P : Set (ℕ × ℕ) :=
  {q | 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ Nat.gcd q.1 q.2 = 1 ∧ IsSquare ((q.1 : ℤ) - q.2) ∧ IsSquare (q.1 + q.2)}

/-- The number of pairs of `P` with y ≤ N. -/
noncomputable def C (N : ℕ) : ℕ := Set.ncard {q : ℕ × ℕ | q ∈ P ∧ q.2 ≤ N}

/-- A120427 (offset 1): the y values of the pairs of `P`, ordered by y, with multiplicity. -/
noncomputable def a (n : ℕ) : ℕ := sInf {y : ℕ | n ≤ C y}

/-- Selle's conjecture: lim a(n)/n = 1/π. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (1 / π)) := by
  sorry

end OMA.S_oeis_a120427
