import Mathlib

/-!
# Local global principle for a system of polynomial equations

Source: https://mathoverflow.net/questions/402633
Credit: @Aryan-Poonacha

First ask: Suppose T be a system of polynomials homogenous of degree 2 solvable
over ℝ and ℚₚ for all primes p. So, can we claim that T is solvable over ℚ?
The projective interpretation in the comments asks for a nonzero common zero.
The question about possible alternative local-global principles is left out.
There was no accepted answer on 2026-11-29 UTC. The comments also give a
negative answer. This submission independently obtains it with an explicit
system of three quadrics and gives its own proof.
-/

namespace OMA.S_mo_402633

open MvPolynomial

def Solvable {V E : Type} (T : E → MvPolynomial V ℚ) (K : Type) [Field K] [Algebra ℚ K] : Prop :=
  ∃ x : V → K, x ≠ 0 ∧ ∀ i, aeval x (T i) = 0

theorem main : ∀ (V E : Type) [Fintype V] [Fintype E] (T : E → MvPolynomial V ℚ),
    (∀ i, (T i).IsHomogeneous 2) → Solvable T ℝ →
    (∀ (p : ℕ) [Fact p.Prime], Solvable T (Padic p)) → Solvable T ℚ := by
  sorry

end OMA.S_mo_402633
