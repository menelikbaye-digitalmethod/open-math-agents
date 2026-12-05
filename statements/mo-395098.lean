import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Effective-rank sample complexity of Gaussian covariance estimation

Source: Yaroslav Bulatov, https://mathoverflow.net/questions/395098 (11 June 2021).
Credit: @DanielSiwecki (AI-assisted).

The source asks whether the ambient dimension logarithm in a sample
covariance bound can be removed for Gaussian data. The answer is yes,
by Koltchinskii and Lounici, Concentration inequalities and moment
bounds for sample covariance operators, Bernoulli 23(1), 2017,
110-133, https://arxiv.org/abs/1405.2468. In Euclidean space their
upper bound is bounded by the trace-based effective-rank expression
below, since (E ||X||)^2 <= E ||X||^2 = trace(Sigma).

We use iid standard real Gaussian coordinates and a deterministic
square factor B of the covariance, so Sigma = B B^T. Every positive
semidefinite covariance admits such a factor, including singular ones.
The covariance estimator assumes a known zero population mean.
For a symmetric matrix, the operator norm is the supremum of the
absolute quadratic form over the Euclidean unit ball. The statement
includes integrability and one constant uniform in dimension, sample
size and covariance. It implies sample complexity O(r/eps^2) for
0 < eps <= 1. This is a formalisation of an existing published result,
not a new theorem or verified proof.
-/

namespace OMA.S_mo_395098

open MeasureTheory ProbabilityTheory

abbrev Mat (d : Nat) := Fin d -> Fin d -> Real
abbrev Data (m d : Nat) := (Fin m × Fin d) -> Real

noncomputable def law (m d : Nat) : Measure (Data m d) :=
  Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1)

noncomputable def cov (d : Nat) (B : Mat d) : Mat d :=
  fun i j => Finset.univ.sum (fun k : Fin d => B i k * B j k)

noncomputable def obs (m d : Nat) (B : Mat d) (x : Data m d) (t : Fin m) (i : Fin d) : Real :=
  Finset.univ.sum (fun k : Fin d => B i k * x (t,k))

noncomputable def empirical (m d : Nat) (B : Mat d) (x : Data m d) : Mat d :=
  fun i j => (Finset.univ.sum (fun t : Fin m => obs m d B x t i * obs m d B x t j)) / (m : Real)

noncomputable def opNorm (d : Nat) (A : Mat d) : Real :=
  sSup { r : Real | exists v : Fin d -> Real,
    Finset.univ.sum (fun i : Fin d => (v i)^2) <= 1 /\
    r = abs (Finset.univ.sum (fun i : Fin d =>
      Finset.univ.sum (fun j : Fin d => v i * A i j * v j))) }

noncomputable def effRank (d : Nat) (B : Mat d) : Real :=
  (Finset.univ.sum (fun i : Fin d => cov d B i i)) / opNorm d (cov d B)

noncomputable def err (m d : Nat) (B : Mat d) (x : Data m d) : Real :=
  opNorm d (fun i j => empirical m d B x i j - cov d B i j)

theorem main : exists C : Real, 0 < C /\
    forall (m d : Nat) (B : Mat d), 0 < m -> 0 < d ->
      0 < opNorm d (cov d B) ->
      Integrable (err m d B) (law m d) /\
      integral (law m d) (err m d B) <= C * opNorm d (cov d B) *
        max (Real.sqrt (effRank d B / (m : Real))) (effRank d B / (m : Real)) := by
  sorry

end OMA.S_mo_395098