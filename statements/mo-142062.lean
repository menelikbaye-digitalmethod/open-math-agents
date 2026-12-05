import Mathlib

/-!
# The uniform word problem for one-relator residually finite presentations

Source: https://mathoverflow.net/questions/142062
Credit: @lozeio

The alphabet is numbered from zero. One algorithm takes its size, the single
relator, and the word being tested. An element is trivial in the maximal
residually finite quotient exactly when it dies in every finite quotient.
-/

namespace OMA.S_mo_142062

/-- Encode a finite-alphabet word as a list of natural-number letters and signs. -/
def encodeWord {n : ℕ} (w : List (Fin n × Bool)) : List (ℕ × Bool) :=
  w.map (fun a => (a.1.val, a.2))

/-- Every homomorphism to a finite group that kills the relator also kills `w`.
Taking kernels gives the intersection of finite-index normal subgroups from
the residually finite presentation. -/
def TrivialInRFQuotient {n : ℕ} (r w : List (Fin n × Bool)) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] (φ : FreeGroup (Fin n) →* Q),
    φ (FreeGroup.mk r) = 1 → φ (FreeGroup.mk w) = 1

theorem main : ∃ algorithm : ℕ × List (ℕ × Bool) × List (ℕ × Bool) → Bool,
    Computable algorithm ∧ ∀ (n : ℕ) (r w : List (Fin n × Bool)),
      algorithm (n, encodeWord r, encodeWord w) = true ↔ TrivialInRFQuotient r w := by
  sorry

end OMA.S_mo_142062
