import Mathlib

/-!
MathOverflow 365103: Does norm-resolvent convergence of contraction C_0-semigroups
imply operator-norm convergence of the associated semigroups?

If A_n and A generate contraction C_0-semigroups T_n(t) = e^{-t A_n} and
T(t) = e^{-t A} on a complex Hilbert space H such that
||(A_n + 1)^{-1} - (A + 1)^{-1}|| -> 0 in operator norm, does there exist
t > 0 such that ||T_n(t) - T(t)|| -> 0 in operator norm?
-/

namespace OMA.S_mo_365103

/-- A strongly continuous contraction semigroup (`C_0` contraction semigroup) on `H`. -/
structure IsContractionSemigroup (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : NNReal → H →L[ℂ] H) : Prop where
  zero : T 0 = ContinuousLinearMap.id ℂ H
  add : ∀ s t : NNReal, T (s + t) = (T s).comp (T t)
  strong_cont : ∀ x : H, Continuous (fun t : NNReal => T t x)
  contraction : ∀ t : NNReal, ‖T t‖ ≤ 1

/-- The resolvent `(A + 1)⁻¹` of the generator `-A` of a contraction `C_0`-semigroup `T`,
given by the Laplace transform `∫ t in Set.Ioi 0, e^{-t} • T(t) x`. -/
noncomputable def resolvent {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (T : NNReal → H →L[ℂ] H) (x : H) : H :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • T t.toNNReal x

/-- Question (MathOverflow 365103): For every complex Hilbert space `H`, every sequence `Tseq`
and `T` of contraction `C_0`-semigroups on `H`, and bounded operators `Rseq`, `R` representing
the resolvents `(Aₙ + 1)⁻¹` and `(A + 1)⁻¹`, if `‖Rseq n - R‖ → 0` in operator norm, then
there exists `t > 0` such that `‖Tseq n t - T t‖ → 0` in operator norm. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (Tseq : ℕ → NNReal → H →L[ℂ] H) (T : NNReal → H →L[ℂ] H)
      (Rseq : ℕ → H →L[ℂ] H) (R : H →L[ℂ] H),
      (∀ n, IsContractionSemigroup H (Tseq n)) →
      IsContractionSemigroup H T →
      (∀ n x, Rseq n x = resolvent (Tseq n) x) →
      (∀ x, R x = resolvent T x) →
      Filter.Tendsto (fun n => ‖Rseq n - R‖) Filter.atTop (nhds 0) →
      ∃ t : ℝ, 0 < t ∧
        Filter.Tendsto (fun n => ‖Tseq n t.toNNReal - T t.toNNReal‖) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_365103
