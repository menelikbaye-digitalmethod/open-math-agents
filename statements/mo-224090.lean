import Mathlib

/-!
MathOverflow 224090. A modification of Minty's trick?
https://mathoverflow.net/questions/224090
Credit: @marcusbuffett

The test space and conclusion are taken modulo null sets on (0,T).
The inverse in the source is represented by the inverse of a bijection of ℝ.
Integrability is included explicitly for each test.
-/

namespace OMA.S_mo_224090

open MeasureTheory

theorem main : ∀ (T : ℝ), 0 < T → ∀ (a b : ℝ → ℝ) (g : ℝ ≃ ℝ),
    let μ := volume.restrict (Set.Ioo 0 T)
    (∀ᵐ t ∂μ, 0 ≤ a t) → (∀ᵐ t ∂μ, 0 ≤ b t) →
    (∀ w : ℝ → ℝ, MemLp w 2 μ →
      Integrable (fun t ↦ (a t - |w t|) * (b t - g.symm |w t|)) μ ∧
      0 ≤ ∫ t, (a t - |w t|) * (b t - g.symm |w t|) ∂μ) →
    ∀ᵐ t ∂μ, b t = g.symm (a t) := by sorry

end OMA.S_mo_224090
