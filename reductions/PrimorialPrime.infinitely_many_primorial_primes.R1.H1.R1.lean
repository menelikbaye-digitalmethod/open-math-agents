import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.R1.H1.R1 of step PrimorialPrime.infinitely_many_primorial_primes.R1.H1
-- Credit: @Oceanswave

/-!
# Index-Unbounded Product Reduction of Kummer Primorial Primes (`PrimorialPrime`)

Eliminates `PrimorialPrime.IsKummerPrimorialPrime`, `Nat.kthPrimorial`, and `Set.Infinite` from
`OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1.H1`: using `n < 2 ^ n ≤ p_n#` to ensure
`p_n# - 1` grows without bound, reduces infinitude of Kummer primorial primes equivalently to the
existence of arbitrarily large indices `n ≥ 2` for which `(∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1`
is prime.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1).Prime) →
  ({q : ℕ | PrimorialPrime.IsKummerPrimorialPrime q}.Infinite)

def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) - 1).Prime

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1
