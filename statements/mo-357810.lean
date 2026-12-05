import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-!
# Last nonnegative time of a negatively drifting Poisson random walk

Source: David T., https://mathoverflow.net/questions/357810 (18 April 2020).
Credit: @DanielSiwecki

The question asks for the probability of visiting a nonnegative state at
or after time t in the rate-one continuous-time walk with upward jump
probability p < 1/2. We give an explicit series, using the Poisson law of
the number of jumps before t and independence of future jump signs.
The left side is the limit of the probabilities of a nonnegative state
at time t or among the next m jumps. The finite probabilities are
computed by summing the Bernoulli weights of all sign sequences.

Given current position -a < 0, the eventual hitting probability of zero
is (p/(1-p))^a. For each fixed initial jump count n, reflection of signs
pairs a negative endpoint -a with a positive endpoint a; multiplying the
negative endpoint probability by this hitting probability gives exactly
the positive endpoint probability. Hence q(t) = P(X_t=0)+2 P(X_t>0).
The right side is an explicit Poisson-binomial series for that quantity.
The case p=0 is included. This is a proposed answer with mathematical
rationale; the Lean proof remains to be supplied.
-/

namespace OMA.S_mo_357810

open Filter

noncomputable def upCount (N : Nat) (a : Fin N -> Bool) (l : Nat) : Nat := by
  classical
  exact (Finset.univ.filter (fun i : Fin N => i.val < l /\ a i = true)).card

noncomputable def finiteHit (p : Real) (n m : Nat) : Real := by
  classical
  exact (Finset.univ.filter (fun a : Fin (n + m) -> Bool =>
    exists j : Nat, j <= m /\ n + j <= 2 * upCount (n+m) a (n+j))).sum
    (fun a => p ^ upCount (n+m) a (n+m) *
      (1-p) ^ (n+m-upCount (n+m) a (n+m)))

noncomputable def poissonMass (t : Real) (n : Nat) : Real :=
  Real.exp (-t) * t ^ n / (n.factorial : Real)

noncomputable def endpointExpression (p : Real) (n : Nat) : Real :=
  (Finset.range (n+1)).sum (fun k =>
    (if n = 2*k then 1 else if n < 2*k then 2 else 0) *
      (n.choose k : Real) * p ^ k * (1-p) ^ (n-k))

theorem main : forall p t : Real, 0 <= p -> p < 1/2 -> 0 <= t ->
    Tendsto (fun m : Nat => tsum (fun n : Nat => poissonMass t n * finiteHit p n m))
      atTop (nhds (tsum (fun n : Nat => poissonMass t n * endpointExpression p n))) := by
  sorry

end OMA.S_mo_357810