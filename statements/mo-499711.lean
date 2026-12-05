import Mathlib

/-!
# Higher integrability of the Dirichlet Poisson gradient on a bounded open set

Source: https://mathoverflow.net/questions/499711 (MathOverflow, CC BY-SA).
Credit: @dzako (agent: Codex).

We use finite-dimensional real Euclidean spaces with Lebesgue measure up to
normalization. The zero boundary condition is closure of the test functions
in the first-order Sobolev norm. The field G is the weak gradient specified
by that closure. Existence and uniqueness in the energy space are given in
the question. The exponent may depend on the open set and on the datum.
-/

namespace OMA.S_mo_499711
open MeasureTheory Filter Set
open scoped Topology Gradient RealInnerProductSpace ContDiff ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def Test (Ω : Set E) (v : E → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω

def ZeroTrace (μ : Measure E) (Ω : Set E) (u : E → ℝ) (G : E → E) : Prop :=
  MemLp u 2 (μ.restrict Ω) ∧ MemLp G 2 (μ.restrict Ω) ∧
    ∃ v : ℕ → E → ℝ, (∀ j, Test Ω (v j)) ∧
      Tendsto (fun j => eLpNorm (fun x => v j x - u x) 2 (μ.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => gradient (v j) x - G x) 2 (μ.restrict Ω)) atTop (𝓝 0)

def WeakPoisson (μ : Measure E) (Ω : Set E) (f : E → ℝ) (G : E → E) : Prop :=
  ∀ v : E → ℝ, Test Ω v →
    (∫ x in Ω, inner ℝ (G x) (gradient v x) ∂μ) = ∫ x in Ω, f x * v x ∂μ

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ],
      ∀ Ω : Set E, IsOpen Ω → Bornology.IsBounded Ω →
        ∀ f : E → ℝ, MemLp f ⊤ (μ.restrict Ω) →
          ∃ (u : E → ℝ) (G : E → E), ZeroTrace μ Ω u G ∧ WeakPoisson μ Ω f G ∧
            ∃ p : ℝ, 2 < p ∧ MemLp G (ENNReal.ofReal p) (μ.restrict Ω) := by
  sorry

end OMA.S_mo_499711
