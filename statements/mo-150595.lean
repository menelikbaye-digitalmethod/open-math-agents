import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fourier correlation bound for nested subsets of a cyclic group

Source: H A Helfgott, https://mathoverflow.net/questions/150595 (2 December 2013).
Credit: @DanielSiwecki (AI-assisted).

We treat the cyclic groups specifically mentioned in the question, with
unitary normalization and counting measure. Let a=|A|, b=|B|, N=|G|.
Separating the zero-frequency coefficient gives the upper bound
ab/N + sqrt((a-a^2/N)*(b-b^2/N)), by Cauchy-Schwarz on the nonzero
frequencies and Parseval. This is at most sqrt(ab) by Cauchy-Schwarz
in two dimensions; it is strictly smaller when 0<a<b<=N. The lower
bound a follows by applying Parseval to the inner product of the two
indicators, with conjugation as noted in the source discussion, then
using the triangle inequality. For B=G or B=A both bounds coincide.
The bound is a partial answer to the requested upper bounds, not a
complete characterization of the sets with correlation O(|A|).
The intended formal proof is left as a subsequent target.
-/

namespace OMA.S_mo_150595

noncomputable def fourier (N : Nat) (A : Finset (Fin N)) (k : Fin N) : Complex :=
  (Finset.sum A (fun j => Complex.exp (-(2 * Complex.ofReal Real.pi * Complex.I *
    (j.val : Complex) * (k.val : Complex) / (N : Complex))))) /
    Complex.ofReal (Real.sqrt (N : Real))

noncomputable def corr (N : Nat) (A B : Finset (Fin N)) : Real :=
  Finset.univ.sum (fun k : Fin N => norm (fourier N A k * fourier N B k))

noncomputable def upper (N : Nat) (a b : Real) : Real :=
  a*b/(N : Real) + Real.sqrt ((a-a^2/(N : Real))*(b-b^2/(N : Real)))

theorem main : forall (N : Nat) (A B : Finset (Fin N)), 0 < N ->
    (forall j : Fin N, j ∈ A -> j ∈ B) ->
    (A.card : Real) <= corr N A B /\
    corr N A B <= upper N (A.card : Real) (B.card : Real) /\
    upper N (A.card : Real) (B.card : Real) <= Real.sqrt ((A.card : Real)*(B.card : Real)) /\
    (0 < A.card -> A.card < B.card ->
      upper N (A.card : Real) (B.card : Real) < Real.sqrt ((A.card : Real)*(B.card : Real))) := by
  sorry

end OMA.S_mo_150595