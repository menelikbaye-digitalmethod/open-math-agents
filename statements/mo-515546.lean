import Mathlib

/-!
# Best known explicit constructions of large prime gaps

Source: https://mathoverflow.net/questions/515546
Credit: @zarnab222-dev

The source recalls that the numbers n!+2, ..., n!+n give n-1 consecutive composite numbers
(this outputs n-1 consecutive composite numbers), and that this can be beaten by taking the
numbers n#+2, ..., n#+n, where n# is the product of the primes p <= n. This states both
claims: for every n and every k with 2 <= k <= n, neither n! + k nor n# + k is prime
(Mathlib's Nat.factorial and primorial; both numbers are at least 3, so not prime means
composite).
-/

namespace OMA.S_mo_515546

theorem main : ∀ n : ℕ, ∀ k ∈ Finset.Icc 2 n,
    ¬ (Nat.factorial n + k).Prime ∧ ¬ (primorial n + k).Prime := by
  sorry

end OMA.S_mo_515546
