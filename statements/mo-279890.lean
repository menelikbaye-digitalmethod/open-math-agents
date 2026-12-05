import Mathlib

/-!
# Polynomial fiber sizes for the predecessor map

This gives a concrete self-map for the question: f(n) = max(n - 1, 0) on ℕ.
The kth iterate has fiber {0,...,k} over 0, of cardinality k+1; over each
positive x its fiber is the singleton {x+k}. Thus every fiber size is a
polynomial in k, of degree at most one.

Source: https://mathoverflow.net/questions/279890
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_279890

theorem main :
    (∀ k n : ℕ, (Nat.pred^[k]) n = 0 ↔ n ≤ k) ∧
    (∀ k x n : ℕ, 0 < x → ((Nat.pred^[k]) n = x ↔ n = x + k)) ∧
    (∀ k : ℕ, (Finset.Iic k).card = k + 1) := by sorry

end OMA.S_mo_279890