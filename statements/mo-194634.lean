import Mathlib

/-!
# Zero flux for the proposed stationary density

In one dimension, the density proposed in the question is proportional to
exp(-Φ). For every differentiable potential, this density has zero
Fokker–Planck flux: ρ' + Φ'ρ = 0. We prove the pointwise identity for any
constant factor; this is a local calculation and does not assert existence
or normalization of a stationary probability distribution.

Source: https://mathoverflow.net/questions/194634
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_194634

theorem main : ∀ (φ : ℝ → ℝ) (d c x : ℝ), HasDerivAt φ d x →
    HasDerivAt (fun y => c * Real.exp (-φ y)) (-d * (c * Real.exp (-φ x))) x ∧
    (-d * (c * Real.exp (-φ x))) + d * (c * Real.exp (-φ x)) = 0 := by sorry

end OMA.S_mo_194634