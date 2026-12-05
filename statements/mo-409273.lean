import Mathlib
/-! # Birkhoff ergodic theorem for ergodic Markov processes
https://mathoverflow.net/questions/409273

Transfer from the canonical process, whose cylinder characterization and ergodic theorem are given in the question. The Markov property is written in integrated form on past events.
-/
namespace OMA.S_mo_409273
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

def past {Ω M : Type*} (X : ℕ → Ω → M) (A : ℕ → Set M) (n : ℕ) : Set Ω :=
  {w | ∀ i < n, X i w ∈ A i}

noncomputable def backward {M : Type*} [MeasurableSpace M] (K : Kernel M M)
    (A : ℕ → Set M) : ℕ → (M → ℝ≥0∞) → M → ℝ≥0∞
  | 0, f => f
  | n+1, f => backward K A n ((A n).indicator (fun x => ∫⁻ y, f y ∂K x))

theorem main : ∀ {M Ω : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace Ω]
    (μ : Measure M) [IsProbabilityMeasure μ] (K : Kernel M M) [IsMarkovKernel K]
    (_stationary : μ.bind K = μ)
    (_ergodic : ∀ A : Set M, MeasurableSet A → (∀ᵐ x ∂μ, x ∈ A → K x A = 1) → μ A = 0 ∨ μ A = 1)
    (L : Kernel M Ω) [IsMarkovKernel L] (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → M) (_adapted : ∀ n, Measurable[F n] (X n))
    (_start : ∀ x, ∀ᵐ w ∂L x, X 0 w = x)
    (_markov : ∀ x n (B : Set Ω), MeasurableSet[F n] B → ∀ g : M → ℝ≥0∞, Measurable g →
      (∫⁻ w in B, g (X (n+1) w) ∂L x) = ∫⁻ w in B, (∫⁻ y, g y ∂K (X n w)) ∂L x)
    (Q : Measure (ℕ → M)) [IsProbabilityMeasure Q]
    (_canonical : ∀ ν : Measure (ℕ → M), IsProbabilityMeasure ν →
      (∀ (A : ℕ → Set M), (∀ i, MeasurableSet (A i)) → ∀ n,
        ν (past (fun i (p : ℕ → M) => p i) A n) = ∫⁻ x, backward K A n (fun _ => 1) x ∂μ) → ν = Q)
    (f : M → ℝ) (_hf : Integrable f μ),
    (∀ᵐ p ∂Q, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (p i)) / n) atTop (𝓝 (∫ x, f x ∂μ))) →
    ∀ᵐ w ∂μ.bind L, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (X i w)) / n) atTop (𝓝 (∫ x, f x ∂μ)) := by sorry
end OMA.S_mo_409273
