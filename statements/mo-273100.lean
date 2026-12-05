import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs

/-!
# Gaps between primes in arithmetic progression with fixed quadratic character

Does there exist ε > 0 depending on d and m such that whenever gcd(d, m) = 1,
gcd(a, m) = 1, χ is a primitive quadratic Dirichlet character modulo d, and x is
sufficiently large, there is a prime p with x < p < x + x^(1 - ε), p ≡ a [MOD m],
and χ(p) = 1?

Source: https://mathoverflow.net/questions/273100
-/

namespace OMA.S_mo_273100

theorem main :
    ∀ (d m a : ℕ), 0 < d → 0 < m → Nat.Coprime d m → Nat.Coprime a m →
      ∀ (χ : DirichletCharacter ℤ d), χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
        ∃ (ε x₀ : ℝ), 0 < ε ∧ ∀ x : ℝ, x₀ ≤ x →
          ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD m] ∧
            x < (p : ℝ) ∧ (p : ℝ) < x + x ^ (1 - ε) ∧ χ (p : ZMod d) = 1 := by
  sorry

end OMA.S_mo_273100
