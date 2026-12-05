import Mathlib

/-!
# A284928: Numbers k for which 2k + p is composite for every prime pair p + q = 2k.

Source: https://oeis.org/A284928
Credit: @Aryan-Poonacha

The comment's final clause invokes the strong Goldbach conjecture as a hypothesis.
The first two values of k are 0 and 1.
-/

namespace OMA.S_oeis_a284928

def PairAt (k p q : ℕ) : Prop := p.Prime ∧ q.Prime ∧ p + q = 2*k

def IsTerm (k : ℕ) : Prop := ∀ p q, PairAt k p q →
    1 < 2*k + p ∧ ¬ (2*k + p).Prime

def Goldbach : Prop := ∀ n : ℕ, 4 ≤ n → Even n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

theorem main :
    (∀ k : ℕ, k = 0 ∨ k = 1 → (¬ ∃ p q, PairAt k p q) ∧ IsTerm k) ∧
    (Goldbach → ∀ k : ℕ, 4 ≤ 2*k → ∃ p q, PairAt k p q) := by
  sorry

end OMA.S_oeis_a284928
