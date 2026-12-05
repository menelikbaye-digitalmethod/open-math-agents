import Mathlib

/-!
# $(1+\epsilon)$-injective Banach spaces, complex scalars

Source: https://mathoverflow.net/questions/132610
Credit: @huddster2000

A Banach space `E` is `λ`-injective (a `𝒫_λ`-space) if every bounded linear operator
`T : X → E` defined on a subspace `X` of a Banach space `Y` extends to a bounded linear
operator `Y → E` of norm at most `λ ‖T‖`. Lindenstrauss proved that a real Banach space
which is `(1 + ε)`-injective for every `ε > 0` is `1`-injective. The question (as edited
by its author) asks for the corresponding statement for complex scalars: a complex
Banach space which is `(1 + ε)`-injective for every `ε > 0` is `1`-injective.

The subspace `X` need not be closed: since `E` is complete, an operator on `X` extends
uniquely and with the same norm to its closure, so this gives the same notion.
-/

namespace OMA.S_mo_132610

/-- `E` is `λ`-injective: operators into `E` from subspaces of complex Banach spaces
extend to the whole space with norm at most `λ` times the original norm. -/
def IsInjectiveWith (lam : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (X : Submodule ℂ Y) (T : X →L[ℂ] E),
    ∃ T' : Y →L[ℂ] E, T'.comp X.subtypeL = T ∧ ‖T'‖ ≤ lam * ‖T‖

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
    (∀ ε : ℝ, 0 < ε → IsInjectiveWith (1 + ε) E) → IsInjectiveWith 1 E := by
  sorry

end OMA.S_mo_132610
