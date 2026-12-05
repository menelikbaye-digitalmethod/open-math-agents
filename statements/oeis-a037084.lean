import Mathlib

/-!
# A037084: the map n -> 3n - 1 (n odd), n -> n / 2 (n even) and its three cycles

A037084 lists the positive integers that never reach 1 under iteration of the
map of A001281. The entry records the conjecture (Benoit Cloitre, May 2002):

  for any x, the iterated process x -> 3x - 1 if x is odd, x -> x / 2 if x is
  even, leads to one of the following three cycles:
  (1, 2), (5, 14, 7, 20, 10), (41, 122, 61, 182, 91, 272, 136, 68, 34, 17,
  50, 25, 74, 37, 110, 55, 164, 82).

Source: https://oeis.org/A037084
Credit: @trnorga

Reading: x ranges over the positive integers, as in the definition of the
sequence (0 is a fixed point of the map and belongs to none of the three
cycles). Landing on a cycle means that some iterate lies in the union of the
three lists above; the lists are genuine cycles of the map.
-/

namespace OMA.S_oeis_a037084

/-- The map of A001281: 3n - 1 on odd n, n / 2 on even n. -/
def step (n : ℕ) : ℕ := if n % 2 = 1 then 3 * n - 1 else n / 2

/-- The union of the three cycles listed in the conjecture:
(1, 2), (5, 14, 7, 20, 10) and
(41, 122, 61, 182, 91, 272, 136, 68, 34, 17, 50, 25, 74, 37, 110, 55, 164, 82). -/
def inCycle (n : ℕ) : Prop :=
  n ∈ ({1, 2, 5, 7, 10, 14, 17, 20, 25, 34, 37, 41, 50, 55, 61, 68, 74, 82,
    91, 110, 122, 136, 164, 182, 272} : Finset ℕ)

/-- Conjecture (OEIS A037084): every positive integer reaches one of the three
cycles (1, 2), (5, 14, 7, 20, 10), (41, 122, 61, 182, 91, 272, 136, 68, 34, 17,
50, 25, 74, 37, 110, 55, 164, 82) under iteration of the map. -/
theorem main : ∀ x : ℕ, 0 < x → ∃ k : ℕ, inCycle ((step^[k]) x) := by
  sorry

end OMA.S_oeis_a037084
