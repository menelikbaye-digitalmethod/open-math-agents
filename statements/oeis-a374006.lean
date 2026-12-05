import Mathlib
/-! # A374006: Product of the first n primes greater than or equal to n.
Source: https://oeis.org/A374006

The primes beginning at the prime-counting offset are exactly the primes at least n;
the product of the first n of these is a quotient of primorials.
-/
namespace OMA.S_oeis_a374006
 theorem main : ∀ n : ℕ, let c := ((Finset.range n).filter Nat.Prime).card
    (∀ i : ℕ, n ≤ Nat.nth Nat.Prime i ↔ c ≤ i) ∧
    (∏ i ∈ Finset.range n, Nat.nth Nat.Prime (c + i)) =
      (∏ i ∈ Finset.range (c + n), Nat.nth Nat.Prime i) /
      (∏ i ∈ Finset.range c, Nat.nth Nat.Prime i) := by sorry
end OMA.S_oeis_a374006
