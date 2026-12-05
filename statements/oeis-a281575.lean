import Mathlib

/-!
# A281575: Numbers k such that (d^2 + (k/d)^2)/2 is prime for all divisors d of k

Source: https://oeis.org/A281575

The generalized Bunyakovsky conjecture implies that for every odd prime `p`, there are infinitely
many terms of the form `p * q` where `q` is prime.
-/

namespace OMA.S_oeis_a281575

def IsA281575 (k : ℕ) : Prop :=
  0 < k ∧ ∀ d ∈ k.divisors, 2 ∣ d ^ 2 + (k / d) ^ 2 ∧ ((d ^ 2 + (k / d) ^ 2) / 2).Prime

theorem main :
    ∀ p : ℕ, p.Prime → Odd p → {q : ℕ | q.Prime ∧ IsA281575 (p * q)}.Infinite := by
  sorry

end OMA.S_oeis_a281575
