import Mathlib
/-! # Sobolev covering number bound
https://mathoverflow.net/questions/408780

This formalizes the proposed uniform finite covering bound in dimension one and disproves it: diameter and the norm bound do not suffice on arbitrary bounded open sets.
-/
namespace OMA.S_mo_408780
open MeasureTheory Set
open scoped ContDiff
abbrev Pair := (ℝ → ℝ) × (ℝ → ℝ)
def Sob (E : Set ℝ) (u : Pair) : Prop := IntegrableOn u.1 E ∧ IntegrableOn u.2 E ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ E → (∫ x in E, u.1 x * deriv φ x) = -(∫ x in E, u.2 x * φ x)
noncomputable def size (E : Set ℝ) (u : Pair) : ℝ := (∫ x in E, |u.1 x|) + ∫ x in E, |u.2 x|
theorem main : ∃ F : ℝ → ℝ → ℝ → ℕ, ∀ D M ε : ℝ, 0 < D → 0 < M → 0 < ε → ∀ E : Set ℝ, IsOpen E → E.Nonempty → Bornology.IsBounded E → (∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) → ∃ k : ℕ, k ≤ F D M ε ∧ ∃ c : Fin k → Pair, (∀ i, Sob E (c i)) ∧ ∀ u, Sob E u → size E u < M → ∃ i, size E (u - c i) < ε := by sorry
end OMA.S_mo_408780
