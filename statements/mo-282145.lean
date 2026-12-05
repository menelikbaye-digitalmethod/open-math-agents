import Mathlib

/-! A Stochastic Dynamical Billiard — https://mathoverflow.net/questions/282145
Counterexample family: launch from any interior (x,y) with velocity (v,0).
Unfolding successive vertical reflections gives horizontal coordinate x+vT;
the contacts up to T are the crossings of positive integer multiples of a.
Every contact has absolute cosine one. No diffuse reflection is triggered. -/
namespace OMA.S_mo_282145
open Filter Topology MeasureTheory

theorem main : ∀ (a b v x y : ℝ), 0 < a → 0 < b → 0 < v →
    x ∈ Set.Ioo 0 a → y ∈ Set.Ioo 0 b →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    ¬ Tendsto (fun T : ℝ => (∫ _ω : Ω, (∑ _j ∈ Finset.range ⌊(x + v*T)/a⌋₊, (1 : ℝ)) ∂P) / T)
      atTop (𝓝 (v / (2*a))) := by sorry
end OMA.S_mo_282145
