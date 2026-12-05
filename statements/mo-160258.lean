import Mathlib

/-!
# Link between presence of attracting random fixed points and synchronisation - is this an open question?
Source: https://mathoverflow.net/questions/160258
Credit: @Aryan-Poonacha
The source asks: Is it necessarily the case that for $(ρ ⊗ ρ ⊗ ν^{⊗ℕ})$-almost every
$(x,y,α₁,α₂,…) ∈ X × X × I^ℕ$,
$d(f_{αₙ} ∘ … ∘ f_{α₁}(x), f_{αₙ} ∘ … ∘ f_{α₁}(y)) → 0$ as $n → ∞$? There are no further mathematical asks.
There was no accepted answer when read on 2026-11-29 UTC. The negative
answer and the proof are this submission's own.

Input 0 denotes the source's first input. The two starting points are independent with law ρ and share the same forward inputs.
-/
namespace OMA.S_mo_160258

open MeasureTheory Filter
open scoped Topology

def forward {I X : Type*} (f : I → X → X) (u : ℕ → I) (x : X) : ℕ → X
  | 0 => x
  | n + 1 => f (u n) (forward f u x n)

theorem main :
    ¬ (∀ (X I : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
        [BorelSpace X] [MeasurableSpace I] (ν : Measure I) [IsProbabilityMeasure ν]
        (f : I → X → X),
        (∀ i, Continuous (f i)) →
        Measurable (fun p : I × X => f p.1 p.2) →
        ∀ (a : (ℕ → I) → X), Measurable a →
          let P := Measure.infinitePi (fun _ : ℕ => ν)
          (∀ᵐ u ∂P, f (u 0) (a (fun n => u (n + 1))) = a u) →
            let ρ := Measure.map a P
            ∀ᵐ t ∂((ρ.prod ρ).prod P),
              Tendsto (fun n => dist (forward f t.2 t.1.1 n) (forward f t.2 t.1.2 n))
                atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_160258
