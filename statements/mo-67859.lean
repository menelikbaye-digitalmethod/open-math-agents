import Mathlib

/-!
# The finite-dimensional distributions of infinite-dimensional limit of finite-dimensional vectors

Source: https://mathoverflow.net/questions/67859
Credit: @Aryan-Poonacha

‘Do we need any additional requirements for the ε and C_k for the existence
of the limit?’ Yes. Even nested positive-definite matrices can give a
coordinate without a limiting distribution. Path coordinate l and matrix
index k denote source coordinate l+1 and size k+1. Centered joint
Gaussianity is expressed by the laws of finite linear combinations.
The second question about distributions when the limits exist is omitted.
There was no accepted answer on 2026-11-29 UTC. The answer and proof
by counterexample here are this submission's own.
-/

namespace OMA.S_mo_67859

open MeasureTheory Filter ProbabilityTheory
open scoped NNReal Topology

noncomputable def theta (C : (k : ℕ) → Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (l n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ((C (n+l))⁻¹).mulVec (fun j ↦ x j.val) ⟨l, by omega⟩

theorem main :
    ∃ μ : Measure (ℕ → ℝ), IsProbabilityMeasure μ ∧
      (∀ (k : ℕ) (v : Fin (k+1) → ℝ), ∃ σ : ℝ≥0,
        μ.map (fun x ↦ ∑ j, v j * x j.val) = gaussianReal 0 σ) ∧
      ∃ C : (k : ℕ) → Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
        (∀ k, (C k).PosDef) ∧
        (∀ k (i j : Fin (k+1)), C (k+1) i.castSucc j.castSucc = C k i j) ∧
        ∃ l : ℕ, ¬ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
          ∀ f : BoundedContinuousFunction ℝ ℝ,
            Tendsto (fun n : ℕ ↦ ∫ x, f (theta C l n x) ∂μ)
              atTop (𝓝 (∫ y, f y ∂ν)) := by
  sorry

end OMA.S_mo_67859
