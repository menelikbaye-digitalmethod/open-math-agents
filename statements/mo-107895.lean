import Mathlib

/-!
# Finite criterion for vanishing sums of powers modulo n

Source: https://mathoverflow.net/questions/107895
Credit: @marcusbuffett

The question asks how to describe the positive integer sequences summing to n whose
power sums vanish modulo n for every positive exponent. This gives a finite criterion:
for a sequence of length l it suffices to check the first l positive exponents.
-/

namespace OMA.S_mo_107895

def powerSum (xs : List ℕ) (k : ℕ) : ℕ := (xs.map fun x => x ^ k).sum

theorem main : ∀ (n : ℕ) (xs : List ℕ), 0 < n → xs.sum = n → (∀ x ∈ xs, 0 < x) →
    ((∀ k : ℕ, 0 < k → n ∣ powerSum xs k) ↔
      (∀ k ∈ Finset.Icc 1 xs.length, n ∣ powerSum xs k)) := by
  sorry

end OMA.S_mo_107895
