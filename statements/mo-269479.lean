import Mathlib

/-!
# MathOverflow 269479: To find a positive function with compact spectrum

Source: https://mathoverflow.net/questions/269479
Credit: @YevhenDiachenko0

The asker wants a non-trivial smooth function `f ≥ 0` on `ℝ²` that vanishes off the cone
`S = {x : |⟨x, e₁⟩| / |x| > δ}` (`e₁ = (0,1)`, `δ > 0`) and whose Fourier transform is supported in
the unit ball `B₁(0)`. We state that such an `f` exists for some `δ > 0`; a disproof rules it out
for every `δ > 0`, in particular for the asker's.
Conventions: `ℝ²` is `EuclideanSpace ℝ (Fin 2)` and `e₁ = EuclideanSpace.single 1 1`; smooth means
`ContDiff ℝ ∞`; the Fourier transform is Mathlib's `𝓕` (kernel `exp(-2πi⟨x,ξ⟩)`) of `f` viewed as
complex valued, taken in the classical sense, read in either of two ways: `f` integrable with `tsupport (𝓕 f) ⊆ B₁(0)`,
or `f = 𝓕⁻ g` for an integrable `g` with `tsupport g ⊆ B₁(0)` (this covers `f ∈ L²`); `supp` is the
closed support `tsupport`. At `x = 0` Lean reads `0/0` as `0`, so `0 ∉ S` (undefined in the source).
Other usual normalisations (kernel `exp(-i⟨x,ξ⟩)`, constant factors) make the support condition
at least as strong as the one stated here.
-/

open scoped FourierTransform

namespace OMA.S_mo_269479

/-- The vector `e₁ = (0,1)` of the question. -/
noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

theorem main : ∃ δ : ℝ, 0 < δ ∧ ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) f ∧ (∃ x, f x ≠ 0) ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x, ¬ (δ < |inner ℝ x e1| / ‖x‖) → f x = 0) ∧
    ((MeasureTheory.Integrable f ∧ tsupport (𝓕 (fun x => (f x : ℂ))) ⊆ Metric.ball 0 1) ∨
     (∃ g : EuclideanSpace ℝ (Fin 2) → ℂ, MeasureTheory.Integrable g ∧
        tsupport g ⊆ Metric.ball 0 1 ∧ ∀ x, (f x : ℂ) = 𝓕⁻ g x)) := by
  sorry

end OMA.S_mo_269479
