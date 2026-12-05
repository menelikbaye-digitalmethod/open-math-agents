import Mathlib
/-! # Variational inference: Does the natural gradient follow (Fisher-Rao) geodesics locally?
https://mathoverflow.net/questions/337263

Counterexample for all three questions: categorical VI with uniform target on three outcomes. In log odds coordinates `Lᵢ = log(pᵢ/p₀)`, the downhill Fisher flow for KL to uniform satisfies `Lᵢ' = -Lᵢ`: the Fisher pairing with tangent `w` is `Σ pᵢ' wᵢ/pᵢ`, while the KL differential is `Σ log(pᵢ) wᵢ` since `Σ wᵢ = 0`. Testing on differences of coordinate vectors gives precisely the log odds equations. Under the square root embedding, Fisher geodesics are great circles. Their planes become affine lines in the projective chart `(sqrt(p₁/p₀), sqrt(p₂/p₀))`; the condition below excludes even an unparametrized local geodesic.
-/
namespace OMA.S_mo_337263

theorem main : ∃ p q r : ℝ → ℝ, (∀ t, 0 < p t ∧ 0 < q t ∧ 0 < r t ∧ p t + q t + r t = 1 ∧
    HasDerivAt (fun s => Real.log (q s / p s)) (-Real.log (q t / p t)) t ∧
    HasDerivAt (fun s => Real.log (r s / p s)) (-Real.log (r t / p t)) t) ∧
    ¬ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ᶠ t in nhds (0 : ℝ), a * Real.sqrt (q t / p t) + b * Real.sqrt (r t / p t) = c := by sorry
end OMA.S_mo_337263
