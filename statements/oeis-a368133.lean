import Mathlib

/-!
# OEIS A368133: A greedy permutation from earlier prime divisors

Source: https://oeis.org/A368133

After 1, 2, 3, take the distinct primes dividing terms before the last
term and remove the primes dividing the last term. Choose the least
unused positive multiple of the product of these primes. When the
product is empty, use the smallest prime that does not divide the last
term instead. The conjecture says every positive integer appears.
-/

open scoped BigOperators

namespace OMA.S_oeis_a368133

noncomputable def divisorFor (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  let earlier := (Finset.range (n + 2)).biUnion fun i => (a i).primeFactors
  let active := earlier \ (a (n + 2)).primeFactors
  if active.Nonempty then ∏ p ∈ active, p
  else sInf {p : ℕ | p.Prime ∧ ¬ p ∣ a (n + 2)}

def FollowsRule (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧ ∀ n : ℕ,
    IsLeast {m : ℕ | 0 < m ∧ (∀ i < n + 3, a i ≠ m) ∧ divisorFor a n ∣ m}
      (a (n + 3))

theorem main :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a368133
