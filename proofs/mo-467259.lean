import OMAStatements.S_mo_467259
import Mathlib

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_467259.main := by
  intro G _ _
  classical
  have h1 : Nat.card (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) ≤ Nat.card (Subgroup G) :=
    Nat.card_le_card_of_surjective _ Quotient.mk''_surjective
  have hinj : Function.Injective (fun H : Subgroup G => (Finset.univ.filter (fun g : {g : G // g ≠ 1} => g.1 ∈ H))) := by
    intro H K hHK
    ext x
    by_cases hx : x = 1
    · subst hx; simp [one_mem]
    · have := congrArg (fun s => (⟨x, hx⟩ : {g : G // g ≠ 1}) ∈ s) hHK
      simpa using this
  have h2 : Nat.card (Subgroup G) ≤ Nat.card (Finset {g : G // g ≠ 1}) :=
    Nat.card_le_card_of_injective _ hinj
  have h3 : Nat.card (Finset {g : G // g ≠ 1}) = 2 ^ (Fintype.card G - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega
