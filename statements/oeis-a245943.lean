import Mathlib

/-!
# A245943: Irregular triangle read by rows of a variation of the Collatz iteration with signature (1,2)

Source: https://oeis.org/A245943
Author of the entry: K. Spage, Aug 11 2014.

Conjecture (from the entry): "Two variations belong to the same subset if their (a)
parameters are the same and their (b) parameters have the same parity. It is conjectured
that any variations belonging to the same subset have equal row lengths."

The variations are those of the entry's general description: "the general formula for the
halting value is h = 6^(b mod 2)*a + b + b mod 2; the general formula for the iterative
mapping function is x -> (x/2 + ceiling(b/2)) if x is even and
x -> (3*x - 2*b + a^(a mod 2)) if x is odd. The minimum starting value is b + 1 + b mod 2".

Formalization notes.
* Rows follow the entry's generalized PARI program `variation(a,b)`: row r (r >= 1) starts
  at x = r + b + b%2 and applies the map until (do-until, so at least one step) x = h.
  The row is (x_0, x_1, ..., x_k) with k >= 1, x_k = h and x_j <> h for 0 < j < k;
  its length is k + 1. `RowLen a b r L` says row r of variation (a,b) has length L.
  A row that never halts has no length, so the statement also says that such rows occur
  for the same r in both variations.
* `b mod 2` is `b % 2` (Lean's `Int.emod`, which like PARI's `%` is 0 or 1 for any
  integer b); `a^(a mod 2)` is `a ^ (a % 2).toNat`; `ceiling(b/2)` is `⌈(b : ℚ) / 2⌉`;
  `x/2` is applied only to even x, where integer division is exact.
* The PARI program restricts to a = 1 or a = 2 ("values of a other than 1 or 2 are not
  always well behaved"); the statement is made for every integer a, which contains those.
  It is stated for all integers b, b' with the same parity and every row r >= 1.
* The entry's first comment also conjectures that every trajectory of A245943 reaches 3;
  that is the Collatz conjecture in disguise and is not part of this statement.
* Control: variation (1,2) reproduces the rows of A245943 (rows 1..12 of the %e lines).
-/

namespace OMA.S_oeis_a245943

/-- The iterative mapping function of variation (a,b). -/
def step (a b x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 + ⌈(b : ℚ) / 2⌉ else 3 * x - 2 * b + a ^ (a % 2).toNat

/-- The halting value h = 6^(b mod 2)*a + b + b mod 2. -/
def halt (a b : ℤ) : ℤ := 6 ^ (b % 2).toNat * a + b + b % 2

/-- The starting value of row r: r + b + b mod 2. -/
def start (b : ℤ) (r : ℕ) : ℤ := r + b + b % 2

/-- Row r of variation (a,b) has length L. -/
def RowLen (a b : ℤ) (r L : ℕ) : Prop :=
  2 ≤ L ∧ (step a b)^[L - 1] (start b r) = halt a b ∧
    ∀ j, 1 ≤ j → j < L - 1 → (step a b)^[j] (start b r) ≠ halt a b

theorem main : ∀ a b b' : ℤ, b % 2 = b' % 2 →
    ∀ r : ℕ, 1 ≤ r → ∀ L : ℕ, RowLen a b r L ↔ RowLen a b' r L := by
  sorry

end OMA.S_oeis_a245943
