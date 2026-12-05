import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Moments of a matrix scaled by independent circular complex Gaussians

Source: John Stark, https://mathoverflow.net/questions/147419 (9 November 2013).
Credit: @DanielSiwecki

The question asks how to calculate the matrix moments E[(D^H T D)^k]
for a circulant Toeplitz matrix T. We give an explicit entrywise formula
valid for any deterministic complex matrix, hence also for the circulant
case. A variance parameter v denotes E|D_ii|^2; the real and imaginary
coordinates are independent centered real Gaussians of variance v/2.

Expanding a matrix power as a sum over walks, a walk from i to j
contributes a product of T entries multiplied by Gaussian factors.
Independent rotational symmetry makes every off-diagonal entry of the
expectation zero. For a closed walk, the Gaussian factor is a product of
moments E|D_ll|^(2*m_l) = v^m_l * m_l!, where m_l counts occurrences
of l among the first k vertices. Thus each closed walk gets weight
v^k times the product of these factorials. The formula includes k=0.
This is an exact finite sum, not a claim of a spectrum-only simplification.
The proof is left for subsequent formal verification.
-/

namespace OMA.S_mo_147419

open MeasureTheory ProbabilityTheory

abbrev Samples (d : Nat) := (Fin d × Fin 2) -> Real

noncomputable def sampleMeasure (d : Nat) (v : NNReal) : Measure (Samples d) :=
  Measure.pi (fun _ : Fin d × Fin 2 => gaussianReal 0 (v / 2))

def z (d : Nat) (x : Samples d) (i : Fin d) : Complex :=
  Complex.mk (x (i, 0)) (x (i, 1))

noncomputable def scaled (d : Nat) (T : Matrix (Fin d) (Fin d) Complex)
    (x : Samples d) : Matrix (Fin d) (Fin d) Complex :=
  fun i j => star (z d x i) * T i j * z d x j

noncomputable def closedWalkMoment (d k : Nat)
    (T : Matrix (Fin d) (Fin d) Complex) (v : NNReal) (i : Fin d) : Complex := by
  classical
  exact (Complex.ofReal (v : Real)) ^ k *
    (Finset.univ.filter (fun a : Fin (k + 1) -> Fin d =>
      a 0 = i /\ a (Fin.last k) = i)).sum (fun a =>
      Finset.univ.prod (fun j : Fin k => T (a j.castSucc) (a j.succ)) *
      Finset.univ.prod (fun l : Fin d =>
        ((Nat.factorial ((Finset.univ.filter (fun j : Fin k => a j.castSucc = l)).card)) : Complex)))

theorem main : forall (d k : Nat) (T : Matrix (Fin d) (Fin d) Complex)
    (v : NNReal) (i j : Fin d),
    integral (sampleMeasure d v) (fun x => ((scaled d T x) ^ k) i j) =
      if i = j then closedWalkMoment d k T v i else 0 := by
  sorry

end OMA.S_mo_147419