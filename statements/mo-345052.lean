import Mathlib

/-! # Lengths of tangles and prime numbers
Source: https://mathoverflow.net/questions/345052

In the prime/primitive closed orbit dictionary the weight `p ^ (-s)` of a prime
is matched with `exp (-s * L)` for an orbit of length `L`. This characterizes
an arithmetic length, not a metric on arbitrary embeddings of a tangle.
-/
namespace OMA.S_mo_345052

/-- The Euler weights determine the length uniquely; an n-digit prime lies in a
length interval one decimal unit wide, of width log 10 (about 2.3). -/
theorem main :
    (∀ p : ℕ, p.Prime → ∀ L : ℝ,
      (∀ s : ℝ, (p : ℝ) ^ (-s) = Real.exp (-s * L)) ↔ L = Real.log p) ∧
    (∀ n p : ℕ, p.Prime → 1 ≤ n → 10 ^ (n - 1) ≤ p → p < 10 ^ n →
      ((n : ℝ) - 1) * Real.log 10 ≤ Real.log p ∧ Real.log p < (n : ℝ) * Real.log 10) ∧
    (2.30 : ℝ) < Real.log 10 ∧ Real.log 10 < (2.35 : ℝ) := by sorry

end OMA.S_mo_345052
