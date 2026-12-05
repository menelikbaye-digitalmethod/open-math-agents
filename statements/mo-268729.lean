import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Order of independent random variables

Source: Sean Eberhard, https://mathoverflow.net/questions/268729 (1 May 2017).
Credit: @DanielSiwecki

The source asks for necessary and sufficient conditions on six nonnegative
ordering probabilities summing to one. Here is a proposed finite algebraic
characterisation for review, rather than an unrestricted existential
restatement. Each marginal distribution may be replaced by one on at most
seven points, preserving all six ordering probabilities. Indeed, fixing the
other two marginals gives a bounded measurable vector of six conditional
ordering probabilities; its expectation lies in the convex hull of its range
(the finite-dimensional barycenter property). Caratheodory's theorem gives
at most seven points. Repeat for the second and third marginal, preserving
all six coordinates each time. Finally replace the union of the supports
by its ordered ranks, preserving ties and strict orders. The union has at
most 21 points. Conversely, any such finite weights define three independent
discrete distributions. Thus the finite criterion below uses only 63 real
weights, nonnegativity, normalisation, and six cubic polynomial equations.
The proof is left open for the platform's statement review.
-/

namespace OMA.S_mo_268729

open MeasureTheory

abbrev Ranking := Equiv.Perm (Fin 3)

def orderEvent (pi : Ranking) : Set (Fin 3 -> Real) :=
  {x | x (pi 0) < x (pi 1) /\ x (pi 1) < x (pi 2)}

def realizable (p : Ranking -> Real) : Prop :=
  exists mu : Fin 3 -> Measure Real,
    (forall i, IsProbabilityMeasure (mu i)) /\
    forall pi : Ranking, Measure.pi mu (orderEvent pi) = ENNReal.ofReal (p pi)

noncomputable def orderingPolynomial (w : Fin 3 -> Fin 21 -> Real)
    (pi : Ranking) : Real := by
  classical
  exact Finset.univ.sum (fun a : Fin 3 -> Fin 21 =>
    if a (pi 0) < a (pi 1) /\ a (pi 1) < a (pi 2) then
      Finset.univ.prod (fun i : Fin 3 => w i (a i)) else 0)

theorem main : forall p : Ranking -> Real,
    (forall pi, 0 <= p pi) -> Finset.univ.sum p = 1 ->
    (realizable p <-> exists w : Fin 3 -> Fin 21 -> Real,
      (forall i j, 0 <= w i j) /\
      (forall i, Finset.univ.sum (w i) = 1) /\
      forall pi : Ranking, orderingPolynomial w pi = p pi) := by
  sorry

end OMA.S_mo_268729