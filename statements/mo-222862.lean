import Mathlib

/-!
# Generalized Ito’s lemma

Source: https://mathoverflow.net/questions/222862
Credit: @marcusbuffett
-/

namespace OMA.S_mo_222862

open Filter Set
open scoped Topology

/-- The pathwise chain rule for a positive base and jumping exponent consists of the ordinary derivative where the two paths are differentiable and an exact left-limit correction at every jump. No Markov or independent-increment structure is needed. -/
theorem main : ∀ (f M : ℝ → ℝ), (∀ t, 0 < f t) → Monotone f → BddAbove (range f) →
    ∀ (t : ℝ), Tendsto f (𝓝[>] t) (𝓝 (f t)) → Tendsto M (𝓝[>] t) (𝓝 (M t)) →
    let g := fun s => f s ^ M s
    Tendsto g (𝓝[>] t) (𝓝 (g t)) ∧
    (∀ (fLeft mLeft : ℝ), Tendsto f (𝓝[<] t) (𝓝 fLeft) → Tendsto M (𝓝[<] t) (𝓝 mLeft) →
      Tendsto (fun s => g t - g s) (𝓝[<] t) (𝓝 (g t - fLeft ^ mLeft))) ∧
    (∀ (df dM : ℝ), HasDerivAt f df t → HasDerivAt M dM t →
      HasDerivAt g (df * M t * f t ^ (M t - 1) + dM * g t * Real.log (f t)) t) := by sorry

end OMA.S_mo_222862
