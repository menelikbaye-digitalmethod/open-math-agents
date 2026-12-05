import Mathlib

namespace OMA.S_mo_392323

/-- Semantic consequence for propositions interpreted over a common space of valuations.
The succedent is disjunctive. -/
def Entails {W : Type} (Γ Δ : Set (W → Prop)) : Prop :=
  ∀ w, (∀ P ∈ Γ, P w) → ∃ Q ∈ Δ, Q w

/-- The proposition at a valuation obtained by internalizing a sequent. -/
def internalize {W : Type} (Γ Δ : Set (W → Prop)) : W → Prop :=
  fun w => (∀ P ∈ Γ, P w) → ∃ Q ∈ Δ, Q w

/-- Title: A question on entailments in sequents
Source: https://mathoverflow.net/questions/392323

The displayed inference is itself an instance of the very same consequence
relation, when the two sequents are read as propositions at a valuation.
It also preserves validity. An implication between global validity judgments,
however, is in general weaker than entailment between internalized sequents. -/
theorem main :
    (∀ (W : Type) (Γ Δ : Set (W → Prop)) (A B : W → Prop),
      Entails {internalize Γ (insert A Δ)}
        {internalize Γ (insert (fun w => A w ∨ B w) Δ)} ∧
      (Entails Γ (insert A Δ) →
        Entails Γ (insert (fun w => A w ∨ B w) Δ))) ∧
    (∃ (W : Type) (Γ Δ Γ' Δ' : Set (W → Prop)),
      (Entails Γ Δ → Entails Γ' Δ') ∧
      ¬ Entails {internalize Γ Δ} {internalize Γ' Δ'}) := by
  sorry

end OMA.S_mo_392323
