import Mathlib

namespace OMA.S_mo_112195

open scoped BigOperators

/-- The multiplicity of each letter in an ordered word. -/
def content {α : Type} [DecidableEq α] {L : ℕ} (w : Fin L → α) :
    α → Fin (L + 1) :=
  fun a => ⟨(Finset.univ.filter fun j => w j = a).card, by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin L))) (fun j => w j = a)
    simpa using Nat.lt_succ_of_le h⟩

/-- All content vectors whose multiplicities sum to the word length. -/
def profiles (α : Type) [Fintype α] [DecidableEq α] (L : ℕ) : Finset (α → Fin (L + 1)) :=
  Finset.univ.filter fun p => (∑ a, (p a : ℕ)) = L

/-- The maximum number of distinct length-`L` words is the integer-programming
optimum obtained by grouping words by content. The equivalence specifies
exactly which cardinalities can be attained under an inventory bound. -/
theorem main : ∀ (α : Type) [Fintype α] [DecidableEq α]
    (L k : ℕ) (inventory : α → ℕ),
    (∃ W : Finset (Fin L → α), W.card = k ∧
      ∀ a, (∑ w ∈ W, (content w a : ℕ)) ≤ inventory a) ↔
    ∃ x : (α → Fin (L + 1)) → ℕ,
      (∀ p ∈ profiles α L, x p ≤ Nat.multinomial Finset.univ (fun a => (p a : ℕ))) ∧
      (∑ p ∈ profiles α L, x p) = k ∧
      ∀ a, (∑ p ∈ profiles α L, x p * (p a : ℕ)) ≤ inventory a := by
  sorry

end OMA.S_mo_112195
