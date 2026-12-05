import Mathlib
/-!
# Composition in function fields
Source: https://mathoverflow.net/questions/368066
Credit: @Aryan-Poonacha
The author asks: Can one extend ∘ continuously to Ω × {v ∈ Ω | deg(v)>0}?
This is the only ask. The thread had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own and were not taken from
the source. The Laurent variable is 1/T. Normalizing |T| to 2 describes the valuation by its open balls.
The dense embedding presents the chosen completion, and the requested extension is continuous as a map of spaces.
-/
namespace OMA.S_mo_368066

open scoped BigOperators

theorem main : ∀ (F Ω : Type*) [Field F] [Fintype F] [NormedField Ω] [CompleteSpace Ω],
    ∀ j : AlgebraicClosure (LaurentSeries F) →+* Ω, DenseRange j →
    (∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
    let e := j.comp (algebraMap (LaurentSeries F) (AlgebraicClosure (LaurentSeries F)))
    (∀ (f : LaurentSeries F) (m : ℤ), ‖e f‖ < (2 : ℝ) ^ (-m) ↔
      ∀ i : ℤ, i ≤ m → f.coeff i = 0) →
    ∃ c : Ω × {y : Ω // 1 < ‖y‖} → Ω, Continuous c ∧
      ∀ f g : LaurentSeries F, ∀ hg : 1 < ‖e g‖,
        c (e f, ⟨e g, hg⟩) =
          ∑' i : ℤ, e (algebraMap F (LaurentSeries F) (f.coeff i)) * (e g) ^ (-i) := by
  sorry

end OMA.S_mo_368066
