import Mathlib

/-!
# Joint ranks as the increasing enumeration of a subset of the naturals

Source: https://mathoverflow.net/questions/466282
Credit: @marcusbuffett
-/

namespace OMA.S_mo_466282

/-- Encode the first sequence by even numbers and the second by odd numbers.
The order on the codes is the merge order, and the increasing enumeration of
their image gives a bijection between tagged positions and ranks. Indices and
ranks are zero-based, so adding one gives the positive ranks of the question. -/
def code (f g : ℕ → ℕ) : ℕ ⊕ ℕ → ℕ
  | .inl i => 2 * f i
  | .inr j => 2 * g j + 1

theorem main :
    ∀ (f g : ℕ → ℕ), StrictMono f → StrictMono g →
      ∃ rank : (ℕ ⊕ ℕ) ≃ ℕ,
        StrictMono (fun i => rank (.inl i)) ∧
        StrictMono (fun j => rank (.inr j)) ∧
        (∀ i j, rank (.inl i) < rank (.inr j) ↔ f i ≤ g j) ∧
        (∀ i j, rank (.inr j) < rank (.inl i) ↔ g j < f i) ∧
        (∀ a b, rank a < rank b ↔ code f g a < code f g b) := by
  sorry

end OMA.S_mo_466282
