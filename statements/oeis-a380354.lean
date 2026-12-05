import Mathlib

/-!
# OEIS A380354: nested totients phi(2 + phi(3 + phi(5 + ... + phi(prime(n)))))

Source: https://oeis.org/A380354
Credit: Sudharsan Rajendiran

A380354(n) = phi(2 + phi(3 + phi(5 + ... + phi(prime(n))))) for `n ≥ 1`, where phi is Euler's
totient function. The entry states two conjectures:
1. every term is one of 1, 2, 4, 6, 8, 12, 16, 20, 18, 40, 72, 96, 64, 48, 42;
2. for `n ≥ 187`, every term is 20 or 64.
We state both, as a conjunction.

Conventions: `Nat.nth Nat.Prime k` is the `(k+1)`-st prime (so the primes are indexed from 0 here);
`a n` folds `p, acc ↦ phi(p + acc)` from the right over the first `n` primes, starting from `0`
(so the innermost term is `phi(prime(n) + 0) = phi(prime(n))`).
-/

namespace OMA.S_oeis_a380354

/-- A380354(n): `phi(2 + phi(3 + ... + phi(prime(n))))`, the right fold over the first `n` primes. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((List.range n).map (Nat.nth Nat.Prime)).foldr (fun p acc => Nat.totient (p + acc)) 0

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      a n ∈ ({1, 2, 4, 6, 8, 12, 16, 20, 18, 40, 72, 96, 64, 48, 42} : Finset ℕ)) ∧
    (∀ n : ℕ, 187 ≤ n → a n = 20 ∨ a n = 64) := by
  sorry

end OMA.S_oeis_a380354
