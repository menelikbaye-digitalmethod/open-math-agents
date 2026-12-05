import Mathlib

namespace OMA.S_mo_446047

/-- Efficiently finding solutions to the Rainbow cryptosystem using quotient spaces.
Source: https://mathoverflow.net/questions/446047

Fixing an input class modulo the first oil space gives a linear equation
in the first oil space modulo the second, followed by a linear correction. -/
theorem main : ∀ (K V Y : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (O₁ O₂ : Submodule K V) (W : Submodule K Y), O₂ ≤ O₁ →
    Module.finrank K O₁ = Module.finrank K Y →
    Module.finrank K O₂ = Module.finrank K W →
    ∀ (P : V → Y) (B : V →ₗ[K] V →ₗ[K] Y),
    (∀ x y, B x y = P (x + y) - P x - P y) →
    (∀ x ∈ O₁, P x ∈ W) → (∀ x ∈ O₂, P x = 0) →
    (∀ x y, y ∈ O₂ → B x y ∈ W) →
    let U := O₂.comap O₁.subtype
    ∀ (x : V) (t : Y),
      ∃ (L : (O₁ ⧸ U) →ₗ[K] (Y ⧸ W)) (M : V → O₂ →ₗ[K] W),
        (∀ a : O₁, L (U.mkQ a) = W.mkQ (B x a)) ∧
        (∀ z : V, ∀ b : O₂, ((M z b : W) : Y) = B z b) ∧
        (∀ a : O₁, W.mkQ (P (x + a)) = W.mkQ (P x) + L (U.mkQ a)) ∧
        (∀ a : O₁, ∀ b : O₂, P (x + a + b) = P (x + a) + (M (x + a) b : Y)) ∧
        ((∃ s : V, s - x ∈ O₁ ∧ P s = t) ↔
          ∃ a : O₁, L (U.mkQ a) = W.mkQ (t - P x) ∧
            ∃ w : W, (w : Y) = t - P (x + a) ∧ w ∈ LinearMap.range (M (x + a))) := by sorry

end OMA.S_mo_446047
