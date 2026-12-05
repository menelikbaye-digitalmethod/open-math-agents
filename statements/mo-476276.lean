import Mathlib

/-! Ground-set bounds for a partial Steiner system (MathOverflow 476276). -/

namespace OMA.S_mo_476276

/-- The packing condition gives a binomial lower bound on ground-set size,
and pairwise disjoint blocks give the universal upper bound `r * k` for `l > 0`.
See https://mathoverflow.net/questions/476276. -/
theorem main :
  ∀ (r k l : ℕ), 0 < l →
    (∀ (n : ℕ) (B : Fin r → Finset (Fin n)), (∀ i, (B i).card = k) →
      (∀ (T : Finset (Fin n)), T.card = l → ∀ i j, T ⊆ B i → T ⊆ B j → i = j) →
      r * k.choose l ≤ n.choose l) ∧
    (∃ B : Fin r → Finset (Fin (r * k)), (∀ i, (B i).card = k) ∧
      (∀ (T : Finset (Fin (r * k))), T.card = l → ∀ i j, T ⊆ B i → T ⊆ B j → i = j)) := by
  sorry

end OMA.S_mo_476276
