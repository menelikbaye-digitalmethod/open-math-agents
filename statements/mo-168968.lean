import Mathlib
/-!
# Pointwise convergence of ergodic averages of unconventional conditional expectations
Source: https://mathoverflow.net/questions/168968
Credit: @Aryan-Poonacha

The question asks: Does $A_N$ converge almost surely? The later remarks also
ask about a maximal bound for arbitrary square-integrable observables, which
is omitted. The post had no accepted answer when read on 2026-11-29.
The answer and proof here are this submission's own.

We use the question's two-sided shift model with discrete finite alphabets.
The one-sided tail is the intersection of the joint coordinate σ-algebras from time n onward.
-/
namespace OMA.S_mo_168968

open MeasureTheory
open scoped BigOperators

noncomputable def futureTail (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableSpace (ℤ → X × Y) :=
  ⨅ n : ℕ, ⨆ i : {j : ℤ // (n : ℤ) ≤ j},
    MeasurableSpace.comap (fun ω : ℤ → X × Y => ω i.val) inferInstance

noncomputable def observed (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (k : ℕ) : MeasurableSpace (ℤ → X × Y) :=
  (⨆ i : Fin (2 * k + 1), MeasurableSpace.comap
    (fun ω : ℤ → X × Y => (ω (i.val : ℤ)).1) inferInstance) ⊔
  (⨆ i : Fin (k + 1), MeasurableSpace.comap
    (fun ω : ℤ → X × Y => (ω (i.val : ℤ)).2) inferInstance)

noncomputable def hit {X Y : Type*} (a : X) (k : ℕ) : (ℤ → X × Y) → ℝ :=
  ({ω : ℤ → X × Y | (ω (2 * (k : ℤ) + 1)).1 = a}).indicator (fun _ => 1)

theorem main : ∀ (X Y : Type) [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure (ℤ → X × Y)) [IsProbabilityMeasure μ]
    (hshift : MeasurePreserving (fun (ω : ℤ → X × Y) (i : ℤ) => ω (i + 1)) μ μ)
    (htail : ∀ s : Set (ℤ → X × Y), @MeasurableSet _ (futureTail X Y) s →
      μ s = 0 ∨ μ s = 1) (a : X),
    let b : ℕ → (ℤ → X × Y) → ℝ := fun k =>
      μ[hit (Y := Y) a k | observed X Y k]
    ∀ᵐ ω ∂μ, ∃ l : ℝ, Filter.Tendsto
      (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, b k ω) / (N : ℝ))
      Filter.atTop (nhds l) := by
  sorry

end OMA.S_mo_168968
