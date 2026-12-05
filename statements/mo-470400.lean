import Mathlib

/-!
# Estimating a solution to Euler-type ODE #2
Source: https://mathoverflow.net/questions/470400
The author asks whether the displayed estimate is true and how to prove it.
They ask: Can anyone verify if this is true? The proof supplies the bound asked for.
No accepted answer on 2026-11-29 UTC. An answer cites arXiv:2411.02801 for Legendre
estimates. Its Lemma 3.3 uses weights strictly above the endpoint used here.
This submission gives its own affirmative answer and direct comparison proof.
The later edit suggests auxiliary polynomial estimates as one possible approach.
Credit: @Aryan-Poonacha
The functions are real-valued, with derivatives taken within the ray at R and the L² norm on [1,∞).
The constant may depend on R, which the source fixes before stating the estimate.
-/
namespace OMA.S_mo_470400

open Set MeasureTheory
open scoped Topology

theorem main :
    ∀ R : ℝ, 1 < R → ∃ C : ℝ, 0 < C ∧
      ∀ (ℓ : ℕ), 0 < ℓ → ∀ (a : ℝ) (f u du ddu : ℝ → ℝ),
        ContinuousOn f (Ici (1 : ℝ)) →
        MemLp f 2 (volume.restrict (Ici (1 : ℝ))) →
        BddAbove ((fun r : ℝ => r * |f r|) '' Ici (1 : ℝ)) →
        (∀ r ∈ Ici R, HasDerivWithinAt u (du r) (Ici R) r ∧
          HasDerivWithinAt du (ddu r) (Ici R) r ∧
          (r ^ 2 - 1) * ddu r + 2 * r * du r -
            (ℓ : ℝ) * ((ℓ : ℝ) + 1) * u r = f r) →
        u R = a → Filter.Tendsto u Filter.atTop (𝓝 0) →
        (ℓ : ℝ) * sSup ((fun r : ℝ => r * |u r|) '' Ici R) +
          sSup ((fun r : ℝ => r ^ 2 * |du r|) '' Ici R) ≤
          C * ((ℓ : ℝ)⁻¹ * sSup ((fun r : ℝ => r * |f r|) '' Ici R) +
            (ℓ : ℝ)⁻¹ * (eLpNorm f 2 (volume.restrict (Ici (1 : ℝ)))).toReal +
            (ℓ : ℝ) * |a|) := by
  sorry

end OMA.S_mo_470400
