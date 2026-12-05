import Mathlib

/-!
# The state of art of the sunflower lemma

Source: https://mathoverflow.net/questions/115069
Credit: @bry789123-star

The post recalls the Erdos-Rado sunflower lemma: a collection of `k` sets `A_i` is a
`k`-sunflower system if `A_i ∩ A_j = Y` for all `i ≠ j` (one common core `Y`), a family is
`s`-uniform if all its sets have `s` elements, and an `s`-uniform family `F` must contain a
`k`-sunflower system if `|F| > s! (k-1)^s`. This lemma is what is stated here. The post's wider
question (the state of the art of the sunflower conjecture, bounded universes) is not stated.
-/

namespace OMA.S_mo_115069

theorem main : ∀ (α : Type) [DecidableEq α] (s k : ℕ) (F : Finset (Finset α)),
    (∀ A ∈ F, A.card = s) → s.factorial * (k - 1) ^ s < F.card →
    ∃ S ⊆ F, S.card = k ∧ ∃ Y : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = Y := by
  sorry

end OMA.S_mo_115069
