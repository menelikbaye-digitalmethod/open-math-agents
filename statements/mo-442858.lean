import Mathlib

/-!
# MathOverflow 442858: Regularity of a sigma-finite measure pushed forward to the completion

Source: https://mathoverflow.net/questions/442858
Credit: @YevhenDiachenko0

Setting of the question: `X` is a metric space, `μ` a sigma-finite measure on the Borel sets of `X`,
`i : X → Y` an isometry with dense range into a complete metric space `Y`, and `μ̂ = i_# μ`, regarded
as a measure on the family of all `B ⊆ Y` with `i ⁻¹' B` Borel in `X`, so `μ̂ B = μ (i ⁻¹' B)`.

The question asks (1) whether `μ̂` is Borel regular on that family, that is, whether every `B` of the
family lies in a Borel set `E ⊆ Y` with `μ̂ E = μ̂ B`; and (2) the possibly weaker property: is there
a Borel `E ⊆ Y` with `Y \ i[X] ⊆ E` and `μ̂ E = 0`?

`main` says that for every such `X, μ, Y, i` at least one of (1), (2) holds (the first disjunct is
(1), the second is (2)); refuting it gives one example in which both fail.
Conventions: `Y` carries its Borel sigma-algebra, `μ̂ E` is written `μ (i ⁻¹' E)`.
-/

namespace OMA.S_mo_442858

open MeasureTheory Set

theorem main : ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SigmaFinite μ]
    (Y : Type) [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (i : X → Y), Isometry i → DenseRange i →
    (∀ B : Set Y, MeasurableSet (i ⁻¹' B) →
        ∃ E : Set Y, MeasurableSet E ∧ B ⊆ E ∧ μ (i ⁻¹' E) = μ (i ⁻¹' B)) ∨
    (∃ E : Set Y, MeasurableSet E ∧ (range i)ᶜ ⊆ E ∧ μ (i ⁻¹' E) = 0) := by
  sorry

end OMA.S_mo_442858
