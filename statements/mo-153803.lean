import Mathlib

/-! # On the infinitesimal generator of a 1-dimensional stochastic heat equation: core and explicit form
Source: https://mathoverflow.net/questions/153803

Disproof of the strongly continuous semigroup premise as stated on the full
state space. The positive-time boundary condition alone prevents even pointwise
continuity at time zero on bounded continuous observables. Consequently the
proposed Hille–Yosida generator and its core cannot be asked for in that setup.
This does not rule out generators on a corrected state space or in other topologies.
-/

open scoped Topology BoundedContinuousFunction
open Filter MeasureTheory

namespace OMA.S_mo_153803

abbrev State := C(Set.Icc (0 : ℝ) 1, ℝ)
noncomputable instance : MeasurableSpace State := borel State
instance : BorelSpace State := ⟨rfl⟩
def leftEnd : Set.Icc (0 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩

/-- No transition family on the full stated state space satisfies both the
positive-time Dirichlet condition and continuity at time zero on every bounded
continuous observable. In particular it cannot satisfy strong continuity in the
supremum norm, required by the proposed Hille–Yosida setup. -/
theorem main :
    ¬ ∃ (μ : ℝ → State → Measure State),
      (∀ t u, IsProbabilityMeasure (μ t u)) ∧
      (∀ u, μ 0 u = Measure.dirac u) ∧
      (∀ t u, 0 < t → ∀ᵐ v ∂(μ t u), v leftEnd = 0) ∧
      (∀ (F : State →ᵇ ℝ) (u : State),
        Tendsto (fun t : ℝ => ∫ v, F v ∂(μ t u))
          (𝓝[Set.Ioi 0] 0) (𝓝 (∫ v, F v ∂(μ 0 u)))) := by sorry

end OMA.S_mo_153803
