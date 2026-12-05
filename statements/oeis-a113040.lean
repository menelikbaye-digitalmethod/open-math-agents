import Mathlib

/-!
# OEIS A113040: signed sums of the first 2n primes equal to 1

Source: https://oeis.org/A113040 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of solutions to +-p(1)+-p(2)+-...+-p(2n)=1 where p(i) is the
i-th prime (offset 1; data 1, 1, 3, 6, 16, 45, ...).

Conjecture (Vaclav Kotesovec, Jun 05 2019): limit_{n->infinity} a(n)^(1/n) = 4.

Formalization notes:
* p(i+1) is `Nat.nth Nat.Prime i`; a choice of signs is a function
  `Fin (2 * n) → Bool` (true for +, false for -), and a(n) counts the choices
  with signed sum 1, computed in ℤ.
* a(n)^(1/n) is the real power `(a n : ℝ) ^ (1 / (n : ℝ))`; the value at n = 0
  does not affect the limit.
-/

namespace OMA.S_oeis_a113040

open Filter Topology

/-- A113040(n): the number of sign choices with ±p(1) ± ... ± p(2n) = 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin (2 * n) → Bool =>
    ∑ i : Fin (2 * n), (if s i then (1 : ℤ) else -1) * (Nat.nth Nat.Prime i : ℤ) = 1).card

/-- Kotesovec's conjecture: a(n)^(1/n) → 4. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 4) := by
  sorry

end OMA.S_oeis_a113040
