import Mathlib

/-! # On computability of sheafification

Source: https://mathoverflow.net/questions/323387

We test the proposed preservation already for constant presheaves of sets on
X = the one-point compactification of the countable discrete space. This is a
Stone space (thus even an affine spectrum). The constant presheaf has the same
presentation on every open, and every restriction is the identity on codes.
Its associated sheaf is the sheaf of locally constant functions into the fiber.
An effective presentation of a bare set gives it, up to bijection, a decidable
(in the recursive sense) domain of natural-number codes.
-/
namespace OMA.S_mo_323387

def HasPresentation (A : Type) : Prop :=
  ∃ p : ℕ → Prop, ComputablePred p ∧ Nonempty (A ≃ {n // p n})

theorem main : ∀ (A : Type) (U : TopologicalSpace.Opens (OnePoint ℕ)),
    HasPresentation A → HasPresentation (LocallyConstant U A) := by sorry

end OMA.S_mo_323387
