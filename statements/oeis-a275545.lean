import Mathlib

/-!
# A275545: Number of new duplicate terms at a given iteration of the Collatz (or 3x+1) map starting with 0

Source: https://oeis.org/A275545

Conjecture (from the entry, comment section): "An empirical observation suggests that the same
sequence of numbers arises if we analogously consider the 3n-1 problem (the Collatz conjecture
can be referred to as the 3n+1 problem)."

Formalization notes.
* The entry's tree has x_0 = [0] and x_(i+1) obtained from x_i by applying both
  x -> 3x+1 and x -> x/2 to every member, over the rationals. A duplicate inherited from
  level i is not new, so (as in the entry's PARI program) we keep each level as a set:
  `level c i` is the set of constant terms at iteration i for the map x -> 3x+c, and
  a(i) = 2*|level(i-1)| - |level(i)| is the number of new duplicates at iteration i, with
  a(0) = 0 (offset 0).
* `a 1` is A275545 (the 3n+1 problem); `a (-1)` is the analogous sequence for the 3n-1 problem
  (x -> 3x-1 and x -> x/2, starting again from 0). The conjecture is that they agree at
  every index.
-/

namespace OMA.S_oeis_a275545

/-- One iteration: apply x -> 3x+c and x -> x/2 to every member of the set. -/
def step (c : ℚ) (s : Finset ℚ) : Finset ℚ :=
  s.image (fun x => 3 * x + c) ∪ s.image (fun x => x / 2)

/-- The set of constant terms at iteration i, starting from {0}. -/
def level (c : ℚ) : ℕ → Finset ℚ
  | 0 => {0}
  | i + 1 => step c (level c i)

/-- Number of new duplicates at iteration n (0 at n = 0). -/
def a (c : ℚ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2 * ((level c n).card : ℤ) - (level c (n + 1)).card

theorem main : ∀ n : ℕ, a 1 n = a (-1) n := by
  sorry

end OMA.S_oeis_a275545
