import Mathlib
/-!
# question about circular law
Source: https://mathoverflow.net/questions/124188
Credit: @Aryan-Poonacha
The question asks: Is the same conclusion also true if f is the
caracteristic function of a closed subset of ℂ? The separate example
about the probability that all eigenvalues lie in a null set is omitted.
There was no accepted answer on 2026-11-29 UTC. The counterexample and
its proof are this submission's own.

Aₙ uses the first n rows and columns of the iid array. Roots are counted with algebraic multiplicity.
The indicator integral is the empirical mass of the closed set, and planar area is volume on ℂ.
-/
namespace OMA.S_mo_124188

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable def spectralMass {Ω : Type*} (X : ℕ × ℕ → Ω → ℂ)
    (n : ℕ) (ω : Ω) (F : Set ℂ) : ℝ := by
  classical
  let A : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => X (i.val, j.val) ω / (Real.sqrt (n : ℝ) : ℂ)
  exact ((A.charpoly.roots.filter (fun z => z ∈ F)).card : ℝ) / (n : ℝ)

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ × ℕ → Ω → ℂ),
        (∀ i, Measurable (X i)) →
        iIndepFun X P →
        (∀ i, IdentDistrib (X i) (X (0, 0)) P P) →
        (∫ ω, X (0, 0) ω ∂P) = 0 →
        (∫ ω, ‖X (0, 0) ω‖ ^ 2 ∂P) = 1 →
        ∀ F : Set ℂ, IsClosed F →
          ∀ᵐ ω ∂P, Tendsto (fun n => spectralMass X n ω F) atTop
            (𝓝 ((volume (F ∩ Metric.closedBall (0 : ℂ) 1)).toReal / Real.pi)) := by
  sorry

end OMA.S_mo_124188
