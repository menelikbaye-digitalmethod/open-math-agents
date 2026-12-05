import Mathlib

/-!
# Zeta function double product

Source: https://mathoverflow.net/questions/190890
Credit: @zarnab222-dev

The asker states that the semiprime zeta product, the product of 1/(1 - q^(-s)) over the
semiprimes q, is rewritable as (prod_i prod_j 1/(1 - (p_i p_j)^(-s)))^(1/2) times
(prod_i 1/(1 - (p_i^2)^(-s)))^(1/2).
This states that identity for Euler products truncated to an arbitrary finite set S of primes:
on the left q runs over the semiprimes (Omega(q) = 2) all of whose prime factors lie in S,
on the right i and j run over S. Restrictions: real s with s > 1 (instead of complex s with
real part above 1), and products truncated to the primes of a finite set S (the infinite
products are the limits of these truncations). Semiprimes are counted with multiplicity, so
squares of primes are included, as in the source.
-/

namespace OMA.S_mo_190890

/-- The Euler factor 1/(1 - n^(-s)). -/
noncomputable def eulerFactor (s : ℝ) (n : ℕ) : ℝ := (1 - (n : ℝ) ^ (-s))⁻¹

/-- The semiprimes (numbers with exactly two prime factors counted with multiplicity) all of
whose prime factors lie in `S`. -/
def semiprimesOver (S : Finset ℕ) : Finset ℕ :=
  (Finset.range ((S.sup id) ^ 2 + 1)).filter
    (fun q => q.primeFactorsList.length = 2 ∧ q.primeFactors ⊆ S)

theorem main : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ s : ℝ, 1 < s →
    ∏ q ∈ semiprimesOver S, eulerFactor s q =
      (∏ i ∈ S, ∏ j ∈ S, eulerFactor s (i * j)) ^ (1 / 2 : ℝ) *
        (∏ i ∈ S, eulerFactor s (i ^ 2)) ^ (1 / 2 : ℝ) := by
  sorry

end OMA.S_mo_190890
