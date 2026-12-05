import Mathlib

/-!
# OEIS A114735: Flat cyclotomic polynomials of every order

https://oeis.org/A114735 asks whether there are flat cyclotomic polynomials
of all orders. The order is the number of distinct odd primes in the
squarefree index, and flatness means every coefficient is in {-1, 0, 1}.
-/

namespace OMA.S_oeis_a114735

theorem main :
    ∀ order : ℕ, ∃ primes : Finset ℕ,
      primes.card = order ∧
      (∀ p ∈ primes, Nat.Prime p ∧ Odd p) ∧
      ∀ k : ℕ, ((Polynomial.cyclotomic (∏ p ∈ primes, p) ℤ).coeff k).natAbs ≤ 1 := by
  sorry

end OMA.S_oeis_a114735
