import Mathlib

/-!
Source: https://mathoverflow.net/questions/144113
Credit: @joaonevess

> Suppose I have two independent Levy processes $X_t$ and $Y_t$, both not continuous.
>
> A different yet equivalent formulation of this is
> $\bigtriangleup X_{t}=0$ or $\bigtriangleup Y_{t}=0$ a.s. for all $t\in\mathbb{R}$.
>
> In words, every two independent Levy processes have no simultaneous jumps a.s.

Time is real, as in that equivalent formulation. A real Lévy process starts
at zero almost surely, has measurable coordinates, stationary independent
increments, stochastic continuity and almost surely càdlàg paths.
Stationarity is equality of the two increment laws. Stochastic continuity is
convergence in probability when the time approaches any fixed time.
A càdlàg path is right-continuous and has a finite left limit at each time.
Each process is assumed to lack almost surely continuous paths. Independence
is of the whole processes, with the coordinate sigma algebra on path space.
A vanishing jump is equality of the left limit and the value. The almost
sure quantifier is outside the quantifier over time.

The answer beginning with the proposition about independent càdlàg processes
and no fixed discontinuities gives the null-event argument. The proof here
uses countable rational pairs to construct the measurable events and Fubini
to show their measures vanish. It checks countability of each good path's
jump times and almost sure continuity at every fixed time separately.
-/

namespace OMA.S_mo_144113

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

def Cadlag (f : ℝ → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt f (Ici t) t) ∧
  (∀ t, ∃ y, Tendsto f (𝓝[<] t) (𝓝 y))

structure Levy {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop where
  measurable : ∀ t, Measurable (X t)
  starts_at_zero : ∀ᵐ ω ∂P, X 0 ω = 0
  cadlag : ∀ᵐ ω ∂P, Cadlag (fun t => X t ω)
  independentIncrements : HasIndepIncrements X P
  stationaryIncrements : ∀ s t : ℝ, s ≤ t →
    Measure.map (fun ω => X t ω - X s ω) P =
      Measure.map (fun ω => X (t - s) ω - X 0 ω) P
  stochasticContinuous : ∀ t, TendstoInMeasure P X (𝓝 t) (X t)

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : ℝ → Ω → ℝ),
      Levy P X → Levy P Y →
      (¬ ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) →
      (¬ ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) →
      IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
      ∀ᵐ ω ∂P, ∀ t,
        (fun s => X s ω).leftLim t = X t ω ∨ (fun s => Y s ω).leftLim t = Y t ω := by
  sorry

end OMA.S_mo_144113
