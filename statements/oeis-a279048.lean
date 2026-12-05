import Mathlib

namespace OMA.S_oeis_a279048

/-- A natural number `n` is practical if every positive integer `m ≤ n` can be
written as a sum of distinct divisors of `n`. -/
def Practical (n : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ n →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ n) ∧ s.sum (fun d => d) = m

theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, Practical (2 ^ k * n) := by
  sorry

end OMA.S_oeis_a279048
