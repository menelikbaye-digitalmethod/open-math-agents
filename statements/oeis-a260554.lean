import Mathlib

/-!
# A260554: Primes p of the form q^2 + 4*r^2 with q and r prime

Source: https://oeis.org/A260554

Primes `p` such that `p = q^2 + 4 * r^2` where `q` and `r` are also primes.
Green and Sawhney proved that this sequence is infinite (verifying a conjecture of Friedlander
and Iwaniec).
-/

namespace OMA.S_oeis_a260554

theorem main :
    {p : ℕ | p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = q ^ 2 + 4 * r ^ 2}.Infinite := by
  sorry

end OMA.S_oeis_a260554
