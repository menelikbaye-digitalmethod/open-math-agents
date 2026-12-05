import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Construction of a sequence with GUE pair correlations

Source: Kurisuto Asutora, https://mathoverflow.net/questions/230851 (11 February 2016).
Credit: @DanielSiwecki

The question asks for an infinite increasing sequence of real numbers
whose normalised pair correlation distribution agrees with the GUE bulk
limit, namely 1 - sinc(pi*u)^2 plus the Dirac mass at zero.

We use unit asymptotic density, expressed by x(n)/n tending to one.
Pair correlations are expressed as convergence against every continuous
compactly supported real test function. The sum is over ordered pairs,
including the diagonal, so the Dirac term contributes exactly f(0).
The theorem states the existence target of the requested construction;
it does not assert a particular notion of computational simplicity.
The stationary sine-kernel determinantal point process is a natural
candidate construction; its almost-sure correlation limit would give
a sequence satisfying the statement.
-/

namespace OMA.S_mo_230851

open MeasureTheory Filter

noncomputable def sineKernel (u : Real) : Real :=
  if u = 0 then 1 else Real.sin (Real.pi * u) / (Real.pi * u)

noncomputable def pairAverage (x : Nat -> Real) (f : Real -> Real)
    (N : Nat) : Real :=
  ((Finset.range N).sum (fun i => (Finset.range N).sum
    (fun j => f (x i - x j)))) / (N : Real)

noncomputable def gueLimit (f : Real -> Real) : Real :=
  f 0 + integral volume (fun u : Real => f u * (1 - sineKernel u ^ 2))

theorem main : exists x : Nat -> Real,
    StrictMono x /\
    Tendsto (fun n : Nat => x n / (n : Real)) atTop (nhds 1) /\
    forall f : Real -> Real, Continuous f -> HasCompactSupport f ->
      Tendsto (pairAverage x f) atTop (nhds (gueLimit f)) := by
  sorry

end OMA.S_mo_230851