import Mathlib

/-!
# Characterizing primes that split completely vs. primes with a given splitting behavior

Source: https://mathoverflow.net/questions/117296
Credit: @bry789123-star

The post recalls, for a prime p and Phi_p(x) = x^(p-1) + x^(p-2) + ... + x + 1, the
elementary fact: a prime l divides a number of the form Phi_p(n) if and only if l = p or
l is congruent to 1 modulo p. That fact is what is stated here (n ranges over the integers,
Phi_p(n) is written as the sum of n^i for i < p). The post's wider question, about describing
the primes with a prescribed splitting type in an abelian extension, is not what is stated.
-/

namespace OMA.S_mo_117296

theorem main : ∀ (p ℓ : ℕ), p.Prime → ℓ.Prime →
    ((∃ n : ℤ, (ℓ : ℤ) ∣ ∑ i ∈ Finset.range p, n ^ i) ↔ (ℓ = p ∨ ℓ ≡ 1 [MOD p])) := by
  sorry

end OMA.S_mo_117296
