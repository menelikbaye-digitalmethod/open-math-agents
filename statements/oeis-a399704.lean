import Mathlib

/-!
# Simultaneous minima for distinct tuples with sum dividing product

Source: https://oeis.org/A399704
Conjecture: Markus Sigg

The last entry is the least a satisfying the divisibility condition
for the tuple (1, …, n - 1, a). Both ratios are integral.
-/

namespace OMA.S_oeis_a399704

def total {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ i, v i

def product {n : ℕ} (v : Fin n → ℕ) : ℕ := ∏ i, v i

def candidate {n : ℕ} (a : ℕ) (i : Fin n) : ℕ :=
  if i.val + 1 = n then a else i.val + 1

theorem main : ∀ n : ℕ, 3 ≤ n →
    ∃ a : ℕ, IsLeast {k : ℕ | n ≤ k ∧ (n - 1) * n / 2 + k ∣ (n - 1).factorial * k} a ∧
      ∀ v : Fin n → ℕ, Function.Injective v → (∀ i, 0 < v i) → total v ∣ product v →
        total (candidate (n := n) a) ≤ total v ∧
        product (candidate (n := n) a) ≤ product v ∧
        product (candidate (n := n) a) / total (candidate (n := n) a) ≤ product v / total v := by
  sorry

end OMA.S_oeis_a399704
