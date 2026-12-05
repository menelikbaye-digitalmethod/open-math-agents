import Mathlib

/-!
# Comparing the face counts of two pyramids over products of simplices

Source: https://mathoverflow.net/questions/363686
Credit: @marcusbuffett

The question supplies the number of k-faces of the t-fold pyramid over the
Minkowski sum of an r-simplex and an s-simplex in complementary subspaces.
Using that formula gives a purely numerical form of the proposed inequality.
The subtractions in the inclusion-exclusion formula are over the integers.
-/
namespace OMA.S_mo_363686

def faces (r s t k : ℕ) : ℤ :=
  (Nat.choose (r + s + t + 2) (k + 2) : ℤ) -
    Nat.choose (s + t + 1) (k + 2) - Nat.choose (r + t + 1) (k + 2) +
    Nat.choose (t + 1) (k + 2)

theorem main : ∀ d r₁ s₁ t₁ r₂ s₂ t₂ k : ℕ,
    2 ≤ d → 0 < r₁ → r₁ < r₂ → 0 < s₂ → s₂ < s₁ → r₁ ≤ s₁ → r₂ ≤ s₂ →
    d = r₁ + s₁ + t₁ → d = r₂ + s₂ + t₂ → d = r₁ * s₁ → d = r₂ * s₂ →
    2 ≤ k → k ≤ d - 2 → faces r₁ s₁ t₁ k < faces r₂ s₂ t₂ k := by sorry

end OMA.S_mo_363686
