import Mathlib
/-! # Non-clean fiber products
https://mathoverflow.net/questions/126214

Local chart obstruction for the pullback of multiplication along zero. The two axis cones must lift through the same point over the origin. -/
namespace OMA.S_mo_126214
open Filter Topology
 theorem main : ¬ ∃ (n : ℕ) (U : Set (Fin n → ℝ)) (p : Fin n → ℝ)
    (f g : (Fin n → ℝ) → ℝ) (a b : ℝ → (Fin n → ℝ)),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 f U ∧ ContDiffOn ℝ 1 g U ∧
    (∀ x ∈ U, f x * g x = 0) ∧ a 0 = p ∧ b 0 = p ∧
    ContinuousAt a 0 ∧ DifferentiableAt ℝ b 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), f (a t) = t) ∧ (∀ᶠ t in 𝓝 (0 : ℝ), g (b t) = t) := by sorry
end OMA.S_mo_126214
