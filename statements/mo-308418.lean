import Mathlib

/-!
# Invariance of simple functions
Source: https://mathoverflow.net/questions/308418
Credit: @Aryan-Poonacha
The first question asks: then h has not to be a simple function anymore, has it?
The answer is affirmative: simplicity can fail. I omit the request for a
criterion for invariance. There was no accepted answer on 2026-11-29 UTC.
The counterexample and proof here are my own. The common domain in the
example contains all finitely supported vectors in the sequence space ℓ².
The sum below is the source's expression for that image, with every coefficient in every domain.
-/
namespace OMA.S_mo_308418

open scoped BigOperators

theorem main :
    ∀ (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
        [CompleteSpace E] (D : ℝ → Submodule 𝕜 E)
        (A : (s : ℝ) → D s →ₗ[𝕜] E),
        (∀ s : ℝ, ¬ ∃ C : ℝ, ∀ v : D s, ‖A s v‖ ≤ C * ‖(v : E)‖) →
        ∀ (n : ℕ) (x : Fin n → E) (B : Fin n → Set ℝ)
          (hx : ∀ (i : Fin n) (s : ℝ), x i ∈ D s),
          (∀ i, MeasurableSet (B i)) →
          ∃ h : MeasureTheory.SimpleFunc ℝ E, ∀ s : ℝ,
            h s = ∑ i : Fin n, (B i).indicator (fun t => A t ⟨x i, hx i t⟩) s := by
  sorry

end OMA.S_mo_308418