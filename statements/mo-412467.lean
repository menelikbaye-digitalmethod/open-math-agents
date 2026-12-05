import Mathlib

/-!
Source: https://mathoverflow.net/questions/412467
Credit: @joaonevess

Question: Can we show that the function
$$f:E^{[0,\:\infty)}\to E^{[0,\:\infty)}\;,\;\;x\mapsto\begin{cases}\left(\Delta x(t)\right)_{t\ge0}&\text{, if }x\text{ is càdlàg}\\0&\text{, otherwise}\end{cases}$$
is measurable with respect to the product $\sigma$-algebra $\mathcal B(E)^{\otimes[0,\:\infty)}$ on $E^{[0,\:\infty)}$?

Here NNReal models the time half-line with its usual topology. Càdlàg means right
continuous at every time and admitting a left limit at every positive time. At
zero the left value is defined to be zero as in the question. The jump is the
current value minus the left value, and the whole output path is zero off the
càdlàg set. Both path spaces use the product of the Borel σ-algebras of the
arbitrary real normed space E.

The thread's answer refutes measurability by showing that any measurable event
depends on countably many coordinates. A real step path has a jump at 1. Changing
one unobserved coordinate above 1 destroys right continuity and hence makes the
extended jump path zero, although the path agrees at every observed coordinate.
-/

open Set Filter Topology

namespace OMA.S_mo_412467

def RightContinuous {E : Type*} [TopologicalSpace E] (x : NNReal → E) : Prop :=
  ∀ t, Tendsto x (𝓝[>] t) (𝓝 (x t))

def Cadlag {E : Type*} [TopologicalSpace E] (x : NNReal → E) : Prop :=
  RightContinuous x ∧ ∀ t > 0, ∃ l, Tendsto x (𝓝[<] t) (𝓝 l)

noncomputable def jumps {E : Type*} [NormedAddCommGroup E] (x : NNReal → E) :
    NNReal → E := by
  classical
  exact fun t => if Cadlag x then
    x t - (if t = 0 then 0 else limUnder (𝓝[<] t) x)
    else 0

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      letI : MeasurableSpace E := borel E
      Measurable (jumps (E := E)) := by
  sorry

end OMA.S_mo_412467
