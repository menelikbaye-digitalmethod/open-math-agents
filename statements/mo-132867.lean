import Mathlib

/-!
# Reducing a System of Polynomial Equations

Source: https://mathoverflow.net/questions/132867
Credit: @marcusbuffett
-/

namespace OMA.S_mo_132867

open scoped BigOperators

open MvPolynomial

/-- The ideal for testing whether an equation follows from a system.
The extra variable witnesses that the candidate equation fails. -/
noncomputable def redundancyIdeal {K : Type*} [Field K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    Ideal (MvPolynomial (Option (Fin n)) K) :=
  Ideal.span (rename some '' S ∪ {1 - X none * rename some p})

/-- An equation may be dropped precisely when the auxiliary ideal contains
one. Testing subsets in increasing cardinality finds a smallest subsystem.
The proposed cancellation in the source fails where x₁₂ vanishes. -/
theorem main :
    (∀ {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
      (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K),
      (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
        redundancyIdeal S p = ⊤) ∧
    (∀ {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
      (S : Finset (MvPolynomial (Fin n) K)) (T : Finset (MvPolynomial (Fin n) K)),
      (zeroLocus K (Ideal.span (T : Set (MvPolynomial (Fin n) K))) = zeroLocus K (Ideal.span (S : Set (MvPolynomial (Fin n) K)))) ↔
        (∀ p ∈ S, redundancyIdeal (↑T : Set (MvPolynomial (Fin n) K)) p = ⊤) ∧
        (∀ p ∈ T, redundancyIdeal (↑S : Set (MvPolynomial (Fin n) K)) p = ⊤)) ∧
    ¬ (∀ a b c : ℂ, a * b + b * c = 0 → a = -c) := by
  sorry

end OMA.S_mo_132867
