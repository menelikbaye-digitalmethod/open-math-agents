import Mathlib

/-!
# Embedding probability spaces in the completion of [0,1]^K
Source: https://mathoverflow.net/questions/176329
Credit: @Aryan-Poonacha
“Can every probability space $(X,\scr F,\mu)$ be $\sigma$-embedded in the completion of the space $[0,1]^K$ (equipped with a product of Lebesgue measure) for some set $K$?”
The question had no accepted answer on 2026-11-29. The embedding acts on
actual measurable sets. Null-measurable sets describe the product completion.
-/

namespace OMA.S_mo_176329

open Set MeasureTheory

universe v

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ],
      ∃ (K : Type v) (f : {s : Set X // MeasurableSet s} → Set (K → unitInterval)),
        let ν := Measure.infinitePi (fun _ : K => (volume : Measure unitInterval))
        Function.Injective f ∧
        (∀ s : {s : Set X // MeasurableSet s},
          NullMeasurableSet (f s) ν ∧ ν (f s) = μ s.1) ∧
        (∀ s : {s : Set X // MeasurableSet s},
          f ⟨(s.1)ᶜ, s.2.compl⟩ = (f s)ᶜ) ∧
        (∀ s : ℕ → {t : Set X // MeasurableSet t},
          f ⟨⋃ j, (s j).1, MeasurableSet.iUnion (fun j => (s j).2)⟩ = ⋃ j, f (s j)) := by
  sorry

end OMA.S_mo_176329
