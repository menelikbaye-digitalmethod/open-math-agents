import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Perturbation of zeros of functions in the Cartwright class

Source: J. Swail, https://mathoverflow.net/questions/469227 (16 April 2024).
Credit: @DanielSiwecki

A nonzero entire function of exponential type is in the Cartwright class
if its positive logarithm is integrable on the real axis against
1/(1+x^2). The positive logarithm is zero at zeros of the function;
Real.log 0 = 0 in Lean gives this convention after taking the maximum.

The source uses the term zero set rather than a zero multiset. We therefore
interpret z as an enumeration without repetitions of the original zero
set, and the perturbed zero set as the range of the perturbed sequence
(coincident perturbed zeros are allowed). Multiplicities are not specified
in the source. The enumeration is indexed by the natural numbers as in
the question. Finite zero sets are trivially handled by polynomials.
-/

namespace OMA.S_mo_469227

open MeasureTheory

def cartwright (F : Complex -> Complex) : Prop :=
  Not (F = (fun _ => 0)) /\
  Differentiable Complex F /\
  (exists C A : Real, 0 < C /\ 0 <= A /\
    forall z : Complex, norm (F z) <= C * Real.exp (A * norm z)) /\
  Integrable (fun x : Real =>
    max (Real.log (norm (F (Complex.ofReal x)))) 0 / (1 + x ^ 2)) volume

theorem main : forall (F : Complex -> Complex) (z p : Nat -> Complex),
    cartwright F -> Function.Injective z ->
    Set.range z = {w : Complex | F w = 0} ->
    (exists M : Real, forall n : Nat, norm (p n) <= M) ->
    exists G : Complex -> Complex, cartwright G /\
      Set.range (fun n : Nat => z n + p n) = {w : Complex | G w = 0} := by
  sorry

end OMA.S_mo_469227