import Mathlib

/-!
# Asymptotic growth of antichains in divisibility posets

Source: https://mathoverflow.net/questions/84207
Credit: @zarnab222-dev

The question recalls the problem Erdős used to ask: prove that if one chooses a subset of {1, ..., n} with more
than floor((n+1)/2) elements, then there are two numbers in this subset with an integer ratio.
This states that assertion for every n. Two numbers of the subset with an integer ratio are two distinct elements
a, b with a dividing b; floor((n+1)/2) is the natural-number division (n + 1) / 2.
-/

namespace OMA.S_mo_84207

theorem main : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → (n + 1) / 2 < S.card →
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ∣ b := by
  sorry

end OMA.S_mo_84207
