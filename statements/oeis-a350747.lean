import Mathlib

/-!
# A350747: Number of iterations required to terminate trajectory mapping described in A349824.

Source: https://oeis.org/A350747

Data (offset 0): 0, 1, 0, 0, 8, 0, 9, 0, 7, 4, 8, 0, 3, 0, 7, 8, 7, 0, 6, 0, 1, 2, 2, 0, 5, ...

Conjecture (from the entry): "From Wolfdieter Lang, Feb 09 2022: Conjecture from A349824: the
iteration f: n -> A349824(n) becomes periodic for each n >= 0. a(n) gives the number of steps
from n to reach the first member of the periodic part."

Formalization notes.
* A349824(n) = (number of prime factors of n with repetition) * (their sum), with
  A349824(0) = 0. `n.primeFactorsList` is the list of prime factors of `n` with repetition
  (empty for 0 and 1), so `f 0 = f 1 = 0`, as in the data of A349824.
* "Becomes periodic" for the start value n: some iterate `f^[i] n` recurs after `p > 0`
  further steps, i.e. the trajectory is eventually periodic. This is what makes a(n), the
  number of steps to the first member of the periodic part, well defined.
* The conjecture is stated for every n >= 0, as in the entry.
-/

namespace OMA.S_oeis_a350747

/-- A349824: (number of prime factors with repetition) times (their sum). -/
def f (n : ℕ) : ℕ := n.primeFactorsList.length * n.primeFactorsList.sum

theorem main : ∀ n : ℕ, ∃ i p : ℕ, 0 < p ∧ f^[i + p] n = f^[i] n := by
  sorry

end OMA.S_oeis_a350747
