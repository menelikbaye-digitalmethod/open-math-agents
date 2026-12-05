import Mathlib

/-!
# An infinitary characterization of the rationals in the language of rings

Source: https://mathoverflow.net/questions/107539
Credit: @marcusbuffett

This fragment of the infinitary language is enough for the question. A
sentence universally quantifies one variable over a single countable
disjunction of ordinary ring formulas in that variable. The disjuncts use
Mathlib's ring language, which contains only zero and one as constants.
The characterization holds among all fields of characteristic zero.
-/

namespace OMA.S_mo_107539

open FirstOrder

structure CountableSentence where
  disjunct : ℤ × ℕ → Language.ring.Formula Unit

def CountableSentence.Holds (s : CountableSentence) (K : Type) [Field K] : Prop :=
  letI := Ring.compatibleRingOfRing K
  ∀ x : K, ∃ i, (s.disjunct i).Realize (fun _ => x)

theorem main : ∃ s : CountableSentence,
    ∀ (K : Type) [Field K] [CharZero K], s.Holds K ↔ Nonempty (ℚ ≃+* K) := by sorry

end OMA.S_mo_107539
