import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lack of exponential L² decay for a heat equation with growing coefficients
Source: https://mathoverflow.net/questions/344907

The parameter is an integer. The equation is invariant under negation of the parameter, so the
decay rate is written in terms of its absolute value. The time horizon and nonempty observation
interval are arbitrary. Endpoints at −1 or 0 are allowed since the observation interval is open.

The weak Dirichlet solution is represented by classical regularization in time. Extend the weak
solution by zero for negative times and convolve in time with smooth nonnegative kernels of
mass one supported in `(0, 1/(j+1))`. The zero initial trace makes the extended equation
distributionally homogeneous in the interior. The convolutions are smooth in time with values
in spatial H¹. The equation gives their second spatial derivative as a continuous function
by the one-dimensional H¹ embedding. They converge in L² in time with values in H¹ and
uniformly in time with values in L². A subsequence gives the almost-everywhere limit used below.
The right trace of each regularization is between zero and one and equals one after its delay.
Conversely, limits in these norms retain the weak equation by integration against test
functions, the Dirichlet traces by continuity of the H¹ trace, and the zero L² initial trace
by uniform convergence.

The claim gives the exponential upper estimate in the revised question and an explicit
positive exponential lower rate for the original question.
-/

namespace OMA.S_mo_344907

open Set Filter MeasureTheory
open scoped Topology

/-- A time regularization of the Dirichlet problem with delay at most `1/(j+1)`. -/
structure Regularization (T : ℝ) (n : ℤ) (j : ℕ) (u : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ Icc (-1) 1)
  timeDifferentiable : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (-1 : ℝ) 1,
    DifferentiableAt ℝ (fun s => u s x) t
  spaceDifferentiable : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (-1 : ℝ) 1,
    DifferentiableAt ℝ (u t) x
  spaceTwiceDifferentiable : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (-1 : ℝ) 1,
    DifferentiableAt ℝ (deriv (u t)) x
  timeDerivativeContinuous : ContinuousOn
    (fun z : ℝ × ℝ => deriv (fun t => u t z.2) z.1) (Ioo 0 T ×ˢ Ioo (-1) 1)
  spaceDerivativeContinuous : ContinuousOn
    (fun z : ℝ × ℝ => deriv (u z.1) z.2) (Ioo 0 T ×ˢ Ioo (-1) 1)
  spaceSecondDerivativeContinuous : ContinuousOn
    (fun z : ℝ × ℝ => deriv (deriv (u z.1)) z.2) (Ioo 0 T ×ˢ Ioo (-1) 1)
  equation : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (-1 : ℝ) 1,
    deriv (fun s => u s x) t - deriv (deriv (u t)) x + (n : ℝ)^2 * u t x = 0
  initial : ∀ x ∈ Icc (-1 : ℝ) 1, u 0 x = 0
  left : ∀ t ∈ Icc 0 T, u t (-1) = 0
  right : ∀ t ∈ Icc 0 T, u t 1 ∈ Icc (0 : ℝ) 1
  rightAfterDelay : ∀ t ∈ Icc 0 T, 1 / ((j : ℝ) + 1) ≤ t → u t 1 = 1

/-- The open cylinder for a prescribed time range and spatial interval. -/
def cylinder (s T a b : ℝ) : Set (ℝ × ℝ) := Ioo s T ×ˢ Ioo a b

/-- The energy solution as a limit of regularizations in the two energy norms. -/
def IsWeakSolution (T : ℝ) (n : ℤ) (u : ℝ → ℝ → ℝ) : Prop :=
  MemLp (Function.uncurry u) 2 (volume.restrict (cylinder 0 T (-1) 1)) ∧
  (∀ t ∈ Icc 0 T, MemLp (u t) 2 (volume.restrict (Ioo (-1 : ℝ) 1))) ∧
  ∃ (v : ℕ → ℝ → ℝ → ℝ) (g : ℝ × ℝ → ℝ),
    (∀ j, Regularization T n j (v j)) ∧
    MemLp g 2 (volume.restrict (cylinder 0 T (-1) 1)) ∧
    (∀ j, MemLp (fun z : ℝ × ℝ => deriv (v j z.1) z.2) 2
      (volume.restrict (cylinder 0 T (-1) 1))) ∧
    Tendsto (fun j => ∫ z in cylinder 0 T (-1) 1,
      (deriv (v j z.1) z.2 - g z)^2) atTop (𝓝 0) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ t ∈ Icc 0 T,
      (∫ x in Ioo (-1 : ℝ) 1, (v j t x - u t x)^2) ≤ ε) ∧
    (∀ᵐ z ∂(volume.restrict (cylinder 0 T (-1) 1)),
      Tendsto (fun j => v j z.1 z.2) atTop (𝓝 (u z.1 z.2)))

/-- The squared space-time L² norm on the observation cylinder. -/
noncomputable def observation (T a b : ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z in cylinder 0 T a b, (u z.1 z.2)^2

theorem main :
    ∀ (T a b : ℝ), 0 < T → -1 ≤ a → a < b → b ≤ 0 →
      ∀ u : ℤ → ℝ → ℝ → ℝ, (∀ n, IsWeakSolution T n (u n)) →
        ∃ (C α c : ℝ) (β : ℝ) (N : ℕ), 0 < C ∧ 0 < α ∧ 0 < c ∧
          ∀ n : ℤ, N ≤ n.natAbs →
            c * Real.exp (-4 * |(n : ℝ)|) ≤ observation T a b (u n) ∧
            observation T a b (u n) ≤
              C / |(n : ℝ)| ^ β * Real.exp (-α * |(n : ℝ)|) := by
  sorry

end OMA.S_mo_344907
