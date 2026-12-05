import Mathlib

/-!
# OEIS A058048: generalized Collatz orbits avoiding 1

Source: https://oeis.org/A058048
Credit: @JensFred

Use the one-factor recurrence in the OEIS definition. At each iterate,
divide by the least prime factor if it is at most p, and otherwise apply
the multiplication step. The linked Murad discussion batches divisions
by distinct small prime factors in its displayed orbits.

The linked discussion conjectures that 3 is the only odd class-I prime.
In the terminology of the catalogue this says that for each prime p > 3
there is a starting value all of whose iterates stay above 1.
https://www.primepuzzles.net/puzzles/puzz_114.htm
-/

namespace OMA.S_oeis_a058048

def generalizedCollatzStep (p x : ℕ) : ℕ :=
  if p < Nat.minFac x then x * p + 1 else x / Nat.minFac x

theorem main :
    ∀ p : ℕ, p.Prime → 3 < p →
      ∃ n : ℕ, 1 < n ∧ ∀ k : ℕ, 1 < (generalizedCollatzStep p)^[k] n := by
  sorry

end OMA.S_oeis_a058048
