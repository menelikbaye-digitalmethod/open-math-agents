import Mathlib

/-!
# Factoring a coprime Gaussian integer vs. factoring its norm

Source: https://mathoverflow.net/questions/140147

Given a Gaussian integer `g = ⟨a, b⟩` (`a + b * i`) with `Int.gcd a b = 1` and norm
`1 < a ^ 2 + b ^ 2`:
1. `g` admits a factorization into Gaussian primes (`List GaussianInt`),
2. Any Gaussian prime factorization `factors` of `g` (i.e., `∀ π ∈ factors, Prime π` and
   `Associated (⟨a, b⟩ : GaussianInt) factors.prod`) maps under the Gaussian norm
   `fun π => π.norm.natAbs` directly to a list of rational primes `p` (each satisfying
   `p = 2 ∨ p % 4 = 1`) whose product equals `(a ^ 2 + b ^ 2).natAbs`,
3. Moreover, `IsCoprime b (a ^ 2 + b ^ 2)` and `a * b⁻¹` is a square root of `-1` in
   `ZMod (a ^ 2 + b ^ 2).natAbs`.
-/

namespace OMA.S_mo_140147

theorem main :
    ∀ (a b : ℤ), Int.gcd a b = 1 → 1 < a ^ 2 + b ^ 2 →
      (∃ factors : List GaussianInt,
        (∀ π ∈ factors, Prime π) ∧
        Associated (⟨a, b⟩ : GaussianInt) factors.prod) ∧
      (∀ factors : List GaussianInt,
        (∀ π ∈ factors, Prime π) →
        Associated (⟨a, b⟩ : GaussianInt) factors.prod →
        (∀ p ∈ factors.map (fun π => π.norm.natAbs), Nat.Prime p ∧ (p = 2 ∨ p % 4 = 1)) ∧
        (factors.map (fun π => π.norm.natAbs)).prod = (a ^ 2 + b ^ 2).natAbs) ∧
      (IsCoprime b (a ^ 2 + b ^ 2) ∧
        ((a : ZMod (a ^ 2 + b ^ 2).natAbs) * (b : ZMod (a ^ 2 + b ^ 2).natAbs)⁻¹) ^ 2 = -1) := by
  sorry

end OMA.S_mo_140147
