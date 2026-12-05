import Mathlib

/-! # Simultaneous diophantine approximation with polynomial bound
Source: https://mathoverflow.net/questions/78233 -/

namespace OMA.S_mo_78233

def Compatible (n k q : ℕ) (a : Fin n → ℚ) (p : Fin n → ℕ) : Prop :=
  ∀ i, (p i).Coprime q ∧ |a i - (p i : ℚ) / q| < 1 / (n : ℚ)^k

/-- Non-identifiability even with the exact denominator `2^n` given, observations
of denominator `n`, and any prescribed inverse-polynomial accuracy. -/
theorem main : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∃ s p p' : Fin n → ℕ,
    (∀ i, (s i).Coprime n) ∧ p ≠ p' ∧
    Compatible n k (2^n) (fun i => (s i : ℚ) / n) p ∧
    Compatible n k (2^n) (fun i => (s i : ℚ) / n) p' := by sorry

end OMA.S_mo_78233
