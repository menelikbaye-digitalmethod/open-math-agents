import Mathlib

/-!
# Exact prime jumps of the Mertens product

Source: https://math.stackexchange.com/questions/1726236
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This isolates a finite feature of the product in the error term.
A composite index leaves the product unchanged. At a prime p,
the jump is the preceding product divided by p-1, and is positive.
-/

namespace OMA.S_mse_1726236

def product (n : ℕ) : ℚ :=
  ∏ p ∈ Finset.range (n+1), if p.Prime then (1-1/(p:ℚ))⁻¹ else 1

theorem main :
    (∀ n, 0 < product n) ∧
    (∀ p, p.Prime → product p-product (p-1)=product (p-1)/((p:ℚ)-1)) ∧
    ∀ n, 0 < n → ¬ n.Prime → product n=product (n-1) := by
  sorry

end OMA.S_mse_1726236