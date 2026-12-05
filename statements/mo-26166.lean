import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Regularized estimation of pairwise probabilities from distributions on rankings

Source: David R. MacIver, https://mathoverflow.net/questions/26166 (27 May 2010).
Credit: @DanielSiwecki (AI-assisted).

The final edit asks for a distribution on permutations with a preference
for the uniform law. Each observed comparison samples an independent
ranking and reports whether item i precedes j. We propose a penalized
likelihood estimator with a symmetric Dirichlet prior of parameter
1+lambda on each ranking, lambda>0. It permits cyclic majority relations,
unlike a scalar Bradley-Terry score model suggested in the answers.

The open simplex of positive ranking weights has dimension n!-1.
For distinct i,j the induced probability is the sum of weights of
rankings where i precedes j. The negative log likelihood is convex
because these probabilities are affine positive functions of the weights.
The negative log prior -lambda*sum log(weight) is strictly convex and
approaches +infinity at the boundary. Every likelihood term is
nonnegative on the simplex. Compactness of a sublevel set therefore
gives existence of a minimizer, and strict convexity gives uniqueness.
For n=0 or 1 there is a singleton simplex, so uniqueness is immediate.
The resulting probabilities satisfy complementarity and the triangle
inequalities 1<=Pij+Pjk+Pki<=2 for three distinct items, since each
individual permutation contributes either one or two of these three
indicators. These are necessary consistency conditions, not a complete
characterization by triangle constraints for arbitrary n. The estimator
uses factorially many ranking weights; no polynomial runtime is claimed.
The Lean statement specifies the optimization and its properties; the
formal proof is left as the subsequent target.
-/

namespace OMA.S_mo_26166

abbrev Ranking (n : Nat) := Equiv.Perm (Fin n)
abbrev Weight (n : Nat) := Ranking n -> Real

def admissible (n : Nat) (w : Weight n) : Prop :=
  (forall r, 0 < w r) /\ Finset.univ.sum w = 1

noncomputable def prob (n : Nat) (w : Weight n) (i j : Fin n) : Real :=
  if i = j then 1/2 else
    (Finset.univ.filter (fun r : Ranking n => r i < r j)).sum w

noncomputable def loss (n : Nat) (W : Fin n -> Fin n -> Nat)
    (lambda : Real) (w : Weight n) : Real :=
  -(Finset.univ.sum (fun i : Fin n => Finset.univ.sum (fun j : Fin n =>
    if i = j then 0 else (W i j : Real) * Real.log (prob n w i j)))) -
    lambda * Finset.univ.sum (fun r : Ranking n => Real.log (w r))

theorem main : forall (n : Nat) (W : Fin n -> Fin n -> Nat) (lambda : Real),
    0 < lambda -> exists w : Weight n,
      admissible n w /\
      (forall v : Weight n, admissible n v -> loss n W lambda w <= loss n W lambda v) /\
      (forall v : Weight n, admissible n v -> loss n W lambda v = loss n W lambda w -> v = w) /\
      (forall i j : Fin n, 0 < prob n w i j /\ prob n w i j < 1 /\
        prob n w i j + prob n w j i = 1) /\
      (forall i j k : Fin n, i ≠ j -> j ≠ k -> k ≠ i ->
        1 <= prob n w i j + prob n w j k + prob n w k i /\
        prob n w i j + prob n w j k + prob n w k i <= 2) := by
  sorry

end OMA.S_mo_26166