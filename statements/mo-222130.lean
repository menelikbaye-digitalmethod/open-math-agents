import Mathlib

namespace OMA.S_mo_222130

/-- MathOverflow 222130. The two summands have all prime factors in
the fixed set of primes; the sum has no such restriction. -/
theorem main :
    ∀ (S : Finset ℕ) (ε : ℝ), (∀ p ∈ S, Nat.Prime p) → 0 < ε →
      {(a, b, c) : ℕ × ℕ × ℕ |
        0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
        a.primeFactors ⊆ S ∧ b.primeFactors ⊆ S ∧
        (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε) < (c : ℝ)}.Finite := by
  sorry

end OMA.S_mo_222130
