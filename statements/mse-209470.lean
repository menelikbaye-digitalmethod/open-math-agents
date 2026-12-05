import Mathlib

/-!
# The asymptotic Fermat implication of the abc bound

Source: https://math.stackexchange.com/questions/209470
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

Assume the abc bound at epsilon equal to one, and let K be a
positive integer upper bound for its constant. The argument from
the question gives an explicit exponent bound for coprime
positive solutions of Fermat's equation: n is less than K + 6.
-/

namespace OMA.S_mse_209470

def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

theorem main : ∀ (K : ℕ) (hK : 0 < K) (abc : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a+b=c → c ≤ K * (rad (a*b*c))^2) (x y z n : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hc : x.Coprime y) (hn : 0 < n) (h : x^n+y^n=z^n), n < K+6 := by
  sorry

end OMA.S_mse_209470
