import Mathlib
/-! # Characterization of the probability density induced by an antisymmetric wave function
https://mathoverflow.net/questions/492160 — the real L² case, for pointwise representatives. -/
namespace OMA.S_mo_492160
open MeasureTheory
abbrev X (n d : ℕ) := Fin n → Fin d → ℝ
noncomputable section
theorem main : ∀ (n d : ℕ), 0 < n → 0 < d → ∀ ρ : X n d → ℝ,
    (∃ ψ : X n d → ℝ, MemLp ψ 2 volume ∧ (0 < ∫ x, ψ x ^ 2) ∧
      (∀ (s : Equiv.Perm (Fin n)) x, ψ (x ∘ s) = (s.sign : ℤ) * ψ x) ∧
      ∀ x, ρ x = ψ x ^ 2 / (∫ y, ψ y ^ 2)) ↔
    Integrable ρ ∧ (∫ x, ρ x) = 1 ∧ (∀ x, 0 ≤ ρ x) ∧
    (∀ (s : Equiv.Perm (Fin n)) x, ρ (x ∘ s) = ρ x) ∧
    ∀ x, ¬ Function.Injective x → ρ x = 0 := by sorry
end
end OMA.S_mo_492160
