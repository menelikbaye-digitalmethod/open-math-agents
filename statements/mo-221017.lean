import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Finite-support minimizers of linear moment-constrained optimization

Source: Arash, https://mathoverflow.net/questions/221017 (15 October 2015).
Credit: @DanielSiwecki (AI-assisted).

The update to the question identifies the fixed-function case as a
semi-infinite linear program and mentions a minimizer with k+1 atoms.
We formulate this case on a compact metric Borel space, with continuous
real objective and k continuous real constraint functions. Feasibility
is assumed. The result does not apply to measure-dependent objectives
such as differential entropy.

For justification, map each point to its (k+1)-dimensional vector of
constraint values and objective value. The attainable moment vectors
are exactly the compact convex hull of this image: expectations lie
in that hull, and convex combinations are realized by atomic laws.
The feasible intersection with the k closed halfspaces is compact,
so an optimum exists. If the hull has affine dimension at most k,
Caratheodory gives at most k+1 support points directly. Otherwise an
optimal moment vector is on the boundary of the full-dimensional hull:
an interior point could decrease the objective coordinate without
changing any constraint coordinate. A supporting hyperplane exposes
a face of dimension at most k. A convex representation of a point
on this face uses only image points in the face; Caratheodory there
again gives at most k+1 support points. Zero weights and repeated
points are allowed to make the indexing uniform.
This is a statement formalisation; the proof remains a target.
-/

namespace OMA.S_mo_221017

open MeasureTheory

def feasible (X : Type) [MeasurableSpace X] (k : Nat)
    (g : Fin k -> X -> Real) (mu : Measure X) : Prop :=
  IsProbabilityMeasure mu /\ forall i : Fin k, integral mu (g i) <= 0

theorem main : forall (X : Type) [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (k : Nat) (f : X -> Real)
    (g : Fin k -> X -> Real), Continuous f ->
    (forall i : Fin k, Continuous (g i)) ->
    (exists mu : Measure X, feasible X k g mu) ->
    exists (x : Fin (k+1) -> X) (w : Fin (k+1) -> Real),
      (forall j, 0 <= w j) /\ Finset.univ.sum w = 1 /\
      (forall i : Fin k, Finset.univ.sum (fun j => w j * g i (x j)) <= 0) /\
      forall mu : Measure X, feasible X k g mu ->
        Finset.univ.sum (fun j => w j * f (x j)) <= integral mu f := by
  sorry

end OMA.S_mo_221017