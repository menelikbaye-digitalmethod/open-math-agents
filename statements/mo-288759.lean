import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic

/-!
# Multiplicative functions with f(p) = p + k and finitely many non-squarefree square values

Does there exist an odd integer k > 1 and a positive-valued multiplicative function
f : ℕ → ℕ such that f(p) = p + k for all sufficiently large odd primes p and only
finitely many positive non-squarefree integers n have f(n) a perfect square?

Source: https://mathoverflow.net/questions/288759
-/

namespace OMA.S_mo_288759

/-- A function f : ℕ → ℕ is multiplicative on positive integers if f(1) = 1, f(n) > 0 for n > 0,
and f(mn) = f(m)f(n) whenever gcd(m, n) = 1. -/
def IsPosMultiplicative (f : ℕ → ℕ) : Prop :=
  f 1 = 1 ∧
  (∀ n : ℕ, 0 < n → 0 < f n) ∧
  (∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m * f n)

theorem main :
    ∃ (k : ℕ) (f : ℕ → ℕ),
      1 < k ∧ Odd k ∧ IsPosMultiplicative f ∧
      (∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → Odd p → f p = p + k) ∧
      {n : ℕ | 0 < n ∧ ¬ Squarefree n ∧ IsSquare (f n)}.Finite := by
  sorry

end OMA.S_mo_288759
