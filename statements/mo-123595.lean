import Mathlib.RingTheory.Nullstellensatz

open MvPolynomial

namespace OMA.S_mo_123595

/-- On a principal open neighborhood of each point, the function is a
polynomial quotient with denominator nonzero throughout that neighborhood. -/
def LocallyRegular {K : Type} [Field K] {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) K)) (f : zeroLocus K J → K) : Prop :=
  ∀ x : zeroLocus K J, ∃ h p q : MvPolynomial (Fin n) K,
    aeval x.val h ≠ 0 ∧ ∀ y : zeroLocus K J, aeval y.val h ≠ 0 →
      aeval y.val q ≠ 0 ∧ aeval y.val q * f y = aeval y.val p

/-- A globally regular function on an affine algebraic set is polynomial,
including when the set is reducible. -/
theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) K)) (f : zeroLocus K J → K),
    LocallyRegular J f ↔ ∃ p : MvPolynomial (Fin n) K,
      ∀ x : zeroLocus K J, f x = aeval x.val p := by
  sorry

end OMA.S_mo_123595
