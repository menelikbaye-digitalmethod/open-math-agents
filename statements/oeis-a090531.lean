import Mathlib

/-!
# OEIS A090531: multiples of n! sandwiched between twin primes

Source: https://oeis.org/A090531 (OEIS Foundation, CC BY-SA 4.0).

Entry: Least multiple of n! sandwiched between twin primes, or 0 if no such
number exists (offset 1; data 4, 4, 6, 72, 240, 12240, ...).

Conjecture (in the entry): No term is zero.

Formalization notes:
* "No term is zero" means: for every n ≥ 1 some positive multiple m of n! has
  m - 1 and m + 1 both prime (m ≥ 4 then, so `m - 1` is the usual integer).
-/

namespace OMA.S_oeis_a090531

/-- For every n ≥ 1 some positive multiple m of n! has m - 1 and m + 1 prime. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ n.factorial ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime := by
  sorry

end OMA.S_oeis_a090531
