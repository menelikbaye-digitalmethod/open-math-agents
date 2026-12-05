import Mathlib

/-!
# Existence of invariant valuations

Source: https://mathoverflow.net/questions/424839
Credit: @marcusbuffett
-/

namespace OMA.S_mo_424839

open scoped BigOperators

/-- Triviality means that every nonzero element has value one, regardless of the
ordered value group. A Frobenius automorphism forces this for every invariant valuation. -/
theorem main :
    (∀ {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
      (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
      (v : Valuation K Γ),
      (∀ x, v (frobeniusEquiv K p x) = v x) ↔ ∀ x ≠ 0, v x = 1) ∧
    ¬ (∀ (K : Type) [Field K] (σ : K ≃+* K),
      ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation K Γ),
        (∃ x ≠ 0, v x ≠ 1) ∧ ∀ x, v (σ x) = v x) := by
  sorry

end OMA.S_mo_424839
