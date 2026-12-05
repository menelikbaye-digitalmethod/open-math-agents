import Mathlib

namespace OMA.S_oeis_a280738

/-- The defining local condition for the paired prime divisibility runs of A280864.
The Lean index starts at zero, which represents the first term. -/
def paired (s : ℕ → ℕ) : Prop :=
  (∀ n, 0 < s n) ∧ Function.Injective s ∧
  (∀ p : ℕ, p.Prime → p ∣ s 0 → p ∣ s 1) ∧
  (∀ (p n : ℕ), p.Prime → p ∣ s (n + 1) →
    (p ∣ s n ↔ ¬ p ∣ s (n + 2)))

/-- Strict lexicographic order on distinct infinite sequences. -/
def lexLess (s t : ℕ → ℕ) : Prop :=
  ∃ n, (∀ j < n, s j = t j) ∧ s n < t n

/-- The product of the distinct shared prime factors of two adjacent terms. -/
def term (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ((s n).gcd (s (n + 1))).primeFactors.prod id

/-- Every squarefree value, and every ordered triple of distinct squarefree
values, occurs arbitrarily far out in A280738. -/
theorem main : ∃ s : ℕ → ℕ,
    paired s ∧ (∀ t, paired t → ¬ lexLess t s) ∧
    (∀ j : ℕ, Squarefree j → ∀ N, ∃ n ≥ N, term s n = j) ∧
    (∀ i j k : ℕ, Squarefree i → Squarefree j → Squarefree k →
      i ≠ j → i ≠ k → j ≠ k → ∀ N,
      ∃ n ≥ N, term s n = i ∧ term s (n + 1) = j ∧ term s (n + 2) = k) := by
  sorry

end OMA.S_oeis_a280738
