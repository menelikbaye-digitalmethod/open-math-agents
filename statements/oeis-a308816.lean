import Mathlib

/-!
# A308816: Primes r of the form p^2 - 2*q^2 with p and q prime

Source: https://oeis.org/A308816

The generalized Dickson conjecture implies that for every prime `q`, there are infinitely many
primes `p` such that `p^2 - 2 * q^2` is prime.
-/

namespace OMA.S_oeis_a308816

theorem main :
    ∀ q : ℕ, q.Prime →
      {p : ℕ | p.Prime ∧ 2 * q ^ 2 < p ^ 2 ∧ (p ^ 2 - 2 * q ^ 2).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a308816
