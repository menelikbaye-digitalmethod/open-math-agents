import Mathlib

/-!
Source: https://mathoverflow.net/questions/411887

Give a condition on the support alone which permits unbounded supports but
forces the Fourier zero set of every nonzero square-integrable function on
that support to have measure zero. It suffices that, for some a > 0, the
square of (1 + |x|) exp(a |x|) be integrable on a measurable support set.
Every compact set satisfies this condition. It also allows, for example,
the union of intervals from n to n + exp(-4n) over the positive integers
(take a = 1). No pointwise bound on f is assumed.

Support is understood up to null sets, as is nonvanishing in L². The support
condition makes f integrable, so the ordinary Fourier integral provides the
continuous representative of its transform. The proof gives real analyticity.
MathOverflow comments discussed obstructions to weaker conditions, without
giving a sufficient condition of the requested kind.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_411887

open MeasureTheory Set
open scoped FourierTransform

noncomputable def weight (a x : ℝ) : ℝ := (1+|x|) * Real.exp (a*|x|)

theorem main :
    (∀ (S : Set ℝ), IsCompact S → ∀ a : ℝ, IntegrableOn (fun x => (weight a x)^2) S) ∧
    (∃ S : Set ℝ, IsOpen S ∧ (∀ n : ℕ, (n:ℝ) ∈ S) ∧ IntegrableOn (fun x => (weight 1 x)^2) S) ∧
    ∀ (S : Set ℝ), MeasurableSet S → ∀ a : ℝ, 0 < a →
      IntegrableOn (fun x => (weight a x)^2) S →
      ∀ f : ℝ → ℂ, MemLp f 2 volume →
      (∀ᵐ x ∂volume, x ∉ S → f x = 0) → (¬ (∀ᵐ x ∂volume, f x = 0)) →
      Integrable f ∧ AnalyticOnNhd ℝ (𝓕 f) univ ∧ volume {ξ : ℝ | 𝓕 f ξ = 0} = 0 := by
  sorry

end OMA.S_mo_411887

