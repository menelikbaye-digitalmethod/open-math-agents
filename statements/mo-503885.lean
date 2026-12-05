import Mathlib

/-!
# Almost idempotent probability measures on finite groups

Source: https://mathoverflow.net/questions/503885
Credit: Sudharsan Rajendiran

Let G be a finite group and μ a probability measure on G, viewed in the convolution algebra ℓ¹(G),
and put δ = ‖μ * μ - μ‖₁. The asker asks whether δ ≤ 1/10 forces the existence of a subgroup H of G
whose normalised indicator ν = 1_H / |H| satisfies ‖μ - ν‖₁ ≤ 5δ. The asker reports having tried and
failed to find a counterexample and describes a proof strategy, so we state the affirmative answer.

Formalisation conventions: measures on the finite group G are functions G → ℝ; a probability
measure is nonnegative with total mass 1; convolution is (μ * λ)(g) = ∑ₓ μ(x) λ(x⁻¹ g); the ℓ¹ norm
is the sum of absolute values over G; ν_H(g) = 1/|H| for g ∈ H and 0 otherwise.
-/

namespace OMA.S_mo_503885

/-- Convolution of two functions on a finite group: (μ * λ)(g) = ∑ₓ μ(x) λ(x⁻¹ g). -/
noncomputable def convo {G : Type} [Group G] [Fintype G] (μ ν' : G → ℝ) (g : G) : ℝ :=
  ∑ x : G, μ x * ν' (x⁻¹ * g)

/-- The ℓ¹ norm of a function on a finite group. -/
noncomputable def l1 {G : Type} [Fintype G] (f : G → ℝ) : ℝ :=
  ∑ g : G, |f g|

open Classical in
/-- The uniform probability measure 1_H / |H| on a subgroup H. -/
noncomputable def unifOn {G : Type} [Group G] (H : Subgroup G) (g : G) : ℝ :=
  if g ∈ H then 1 / (Nat.card H : ℝ) else 0

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (μ : G → ℝ),
      (∀ g, 0 ≤ μ g) → ∑ g : G, μ g = 1 →
      l1 (fun g => convo μ μ g - μ g) ≤ 1 / 10 →
      ∃ H : Subgroup G, l1 (fun g => μ g - unifOn H g) ≤ 5 * l1 (fun g => convo μ μ g - μ g) := by
  sorry

end OMA.S_mo_503885
