import Mathlib

/-!
# All solutions to a pair of budget-balanced integral equations

Source: https://mathoverflow.net/questions/172499 and the author's corrections in the
comments on https://mathoverflow.net/a/172611.
Credit: @edjez. Aaron Meyerowitz suggested the separable family in the source discussion.
-/

namespace OMA.S_mo_172499

abbrev unitInterval : Set ℝ := Set.Icc 0 1

/-- The first allocation is `1/2 + g x y`, and the second is `1/2 + g y x`.
Skew symmetry gives total allocation one. The author's correction makes monotonicity weak. -/
def Allocation (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ unitInterval, ∀ y ∈ unitInterval, |g x y| ≤ 1/2) ∧
  (∀ x ∈ unitInterval, ∀ y ∈ unitInterval, g x y = -g y x) ∧
  ∀ y ∈ unitInterval, MonotoneOn (fun x => g x y) unitInterval

/-- The constant half cancels in the payment formula. The other agent uses transposed bids. -/
noncomputable def payment (g : ℝ → ℝ → ℝ) (x y : ℝ) := x * g x y - ∫ t in 0..x, g t y

/-- Each free boundary payment depends only on the other agent's bid. -/
def Balanced (g : ℝ → ℝ → ℝ) : Prop := ∃ a b : ℝ → ℝ,
  ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, a y + payment g x y + b x + payment g y x = 0

/-- On strictly ordered bids the two boundary profiles determine the allocation pointwise.
The profiles have equal primitives, so they may take different values at jumps. -/
theorem main : ∀ g : ℝ → ℝ → ℝ, Allocation g → (Balanced g ↔
    (∀ x ∈ unitInterval, ∀ y ∈ unitInterval, y < x → g x y = g x 0 + g 1 y - g 1 0) ∧
    (∀ x ∈ unitInterval, (∫ t in 0..x, g t 0) = ∫ t in 0..x, (g 1 0 - g 1 t))) := by
  sorry

end OMA.S_mo_172499
