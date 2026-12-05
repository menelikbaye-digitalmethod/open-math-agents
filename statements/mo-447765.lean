import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Schrödinger bridges for nonquadratic costs

Source: https://mathoverflow.net/questions/447765/schr%C3%B6dinger-bridge-for-other-costs

For finite path spaces, the reference conditional law on each endpoint fiber
lifts any feasible endpoint law and realizes the endpoint relative entropy.
For arbitrary finite costs, the Gibbs weights give the exact finite
entropy-regularized objective up to its normalization constant.

For a power Lagrangian |v|^p with p > 1, the proposed increment kernels
exp(-t |x/t|^p / ε) have dilation exponent 1−1/p. If a nondegenerate
square-integrable law with this scaling is consistent under adding two
independent unit increments, additivity of variance forces p = 2.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators

noncomputable section

namespace BridgeCost

def powerScale (p t : ℝ) : ℝ := t^(1-1/p)

def powerKernel (p eps t x : ℝ) : ℝ := Real.exp (-(t*|x/t|^p)/eps)

def endpointMass {W E : Type*} [Fintype W] [DecidableEq E]
    (endpoints : W → E) (p : W → ℝ) (e : E) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w => endpoints w = e), p w

def liftEndpoint {W E : Type*} [Fintype W] [DecidableEq E]
    (endpoints : W → E) (reference : W → ℝ) (target : E → ℝ) (w : W) : ℝ :=
  (target (endpoints w) / endpointMass endpoints reference (endpoints w)) * reference w

def relativeEntropy {W : Type*} [Fintype W] (p q : W → ℝ) : ℝ :=
  ∑ w, p w * Real.log (p w / q w)

def gibbsNormalizer {E : Type*} [Fintype E] (cost : E → ℝ) (ε : ℝ) : ℝ :=
  ∑ e, Real.exp (-cost e/ε)

def gibbsMass {E : Type*} [Fintype E] (cost : E → ℝ) (ε : ℝ) (e : E) : ℝ :=
  Real.exp (-cost e/ε) / gibbsNormalizer cost ε

end BridgeCost

namespace OMA.S_mo_447765

open BridgeCost

theorem main :
    (∀ (W E : Type*) [Fintype W] [Fintype E] [DecidableEq E]
      (endpoints : W → E) (p r : W → ℝ), (∀ w, 0 ≤ p w) → (∀ w, 0 < r w) →
      (∀ e, 0 < endpointMass endpoints r e) →
      let η := endpointMass endpoints p
      let q := liftEndpoint endpoints r η
      (∀ e, endpointMass endpoints q e = η e) ∧ (∀ w, 0 ≤ q w) ∧
        relativeEntropy p r = relativeEntropy η (endpointMass endpoints r) +
          relativeEntropy p q ∧ 0 ≤ relativeEntropy p q) ∧
    (∀ (E : Type*) [Fintype E] [Nonempty E] (cost p : E → ℝ) (ε : ℝ), 0 < ε →
      (∑ e, p e * cost e) + ε * (∑ e, p e * Real.log (p e)) =
        ε * relativeEntropy p (gibbsMass cost ε)
          - (ε * Real.log (gibbsNormalizer cost ε)) * (∑ e, p e)) ∧
    (∀ (p eps t x : ℝ), 1 < p → 0 < t →
      powerKernel p eps t x = powerKernel p eps 1 (x/powerScale p t)) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) (p : ℝ),
      1 < p → MemLp X 2 μ → MemLp Y 2 μ → (X ⟂ᵢ[μ] Y) → 0 < Var[X; μ] →
      μ.map X = μ.map Y → μ.map (X+Y) = μ.map (fun ω => powerScale p 2 * X ω) → p=2) := by
  sorry

end OMA.S_mo_447765
