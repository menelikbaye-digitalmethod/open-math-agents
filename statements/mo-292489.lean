import Mathlib

/-! # Localization principle in integration over supermanifolds
https://mathoverflow.stackexchange.com/questions/292489

In the flow of Q² the second odd coordinate becomes ψ₂+t C'(x) ψ₁.
Evaluation of this shear coefficient at x is continuous, hence a compact group containing the flow would have compact coefficient bounds at each x. -/
namespace OMA.S_mo_292489
open Real
noncomputable def coeff (f C : ℝ → ℝ) (x : ℝ) := -exp (-f x) * deriv f x / C x

theorem main :
    (∀ C : ℝ → ℝ, (∀ x, ∃ K : Set ℝ, IsCompact K ∧ ∀ t : ℝ, t * deriv C x ∈ K) ↔ ∀ x, deriv C x = 0) ∧
    (∀ (T : ℝ) (H : ℝ → ℝ), 0 < T → Function.Periodic H T → ContDiff ℝ 1 H → (∀ x, H x ≠ 0) →
      (∫ x in 0..T, coeff (fun y => H y ^ 2 / 2) (fun y => -H y) x) = 0) ∧
    (∃ f C : ℝ → ℝ, Function.Periodic f (2 * π) ∧ Function.Periodic C (2 * π) ∧ ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ C ∧ (∀ x, C x ≠ 0) ∧
      (∫ x in 0..2 * π, coeff f C x) ≠ 0) ∧
    (∀ f : ℝ → ℝ, ∀ c : ℝ, Function.Periodic f (2 * π) → ContDiff ℝ 1 f → c ≠ 0 →
      (∫ x in 0..2 * π, coeff f (fun _ => c) x) = 0) := by sorry
end OMA.S_mo_292489
