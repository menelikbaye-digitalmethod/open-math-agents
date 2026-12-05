import Mathlib

/-!
# Best responses and Nash equilibria in probability densities

Source: https://mathoverflow.net/questions/330789
Credit: @marcusbuffett

Against a fixed opponent, u is the expected payoff of a pure action.
The first equivalence gives the best-response condition for each player.
The second assertion applies the conditions to the continuous game with
payoffs F₁(x,y) = x and F₂(x,y) = 0. No pair of probability densities is
an equilibrium in this game. Endpoints have Lebesgue measure zero.
-/
namespace OMA.S_mo_330789

open MeasureTheory Set
noncomputable abbrev μ : Measure ℝ := volume.restrict (Ioo 0 1)

def Density (f : ℝ → ℝ) : Prop :=
  Integrable f μ ∧ (0 ≤ᵐ[μ] f) ∧ (∫ x, f x ∂μ) = 1

noncomputable def value (u f : ℝ → ℝ) : ℝ := ∫ x, u x * f x ∂μ

def Best (u f : ℝ → ℝ) : Prop := ∀ g, Density g → value u g ≤ value u f

theorem main :
    (∀ u f : ℝ → ℝ, AEStronglyMeasurable u μ → (∀ᵐ x ∂μ, ‖u x‖ ≤ 1) →
      Density f → (Best u f ↔ ∀ᵐ x ∂μ, u x ≤ value u f)) ∧
    ¬ ∃ f g : ℝ → ℝ, Density f ∧ Density g ∧
      Best (fun x => ∫ y, x * g y ∂μ) f ∧ Best (fun _ => ∫ x, 0 * f x ∂μ) g := by sorry

end OMA.S_mo_330789
