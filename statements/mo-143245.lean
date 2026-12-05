import Mathlib
/-! # Distribution of the weighted exponential Wiener integral by Gaussian quadrature limits
https://mathoverflow.net/questions/143245 -/
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace OMA.S_mo_143245
noncomputable def grid (n : ℕ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 (1 / ((n:NNReal)+1)))
def walk (z : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, z i
noncomputable def approxVal (t μ β : ℝ) (q : ℝ → ℝ) (n : ℕ) (v : ℕ → ℝ) : ℝ := ∫ s in (0:ℝ)..t, q s * Real.exp (μ + β * v ⌊s * ((n:ℝ)+1)⌋₊)
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (t μ β : ℝ) (ht : 0 < t) (q : ℝ → ℝ) (hq : Continuous q) (W : ℝ → Ω → ℝ), (∀ᵐ w ∂P, Continuous (fun s => W s w)) → (∀ n : ℕ, HasLaw (fun w (k : ℕ) => W ((k:ℝ)/((n:ℝ)+1)) w) ((grid n).map walk) P) → ∀ (f : ℝ → ℝ) (hf : Continuous f) (hbound : ∀ x, |f x| ≤ 1), Tendsto (fun n : ℕ => ∫ z, f (approxVal t μ β q n (walk z)) ∂grid n) atTop (𝓝 (∫ w, f (∫ s in (0:ℝ)..t, q s * Real.exp (μ + β * W s w)) ∂P)) := by sorry
end OMA.S_mo_143245
