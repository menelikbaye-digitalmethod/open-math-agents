import Mathlib

/-!
# Rook polynomial of a quasi-Ferrers board

Source: https://mathoverflow.net/questions/193710
Question by ruadath.

For the boards in the question with an interval of allowed rows in each column,
the coefficient of degree `k` in the rook polynomial is an alternating sum of
full-column rook counts on Ferrers boards. Choose `k` columns, then choose a
subset on which to use the lower heights instead of the upper heights. In each
summand all columns start at row zero, so sorting them by height gives a Ferrers board.
-/

namespace OMA.S_mo_193710

open Finset
open scoped BigOperators

/-- The number of nonattacking placements of exactly one rook in every column of `s`. -/
noncomputable def fullRookCount {m n : ℕ} (s : Finset (Fin n))
    (allowed : s → Fin m → Prop) : ℤ := by
  classical
  exact ∑ r : s ↪ Fin m, if ∀ i, allowed i (r i) then 1 else 0

theorem main :
    ∀ (m n k : ℕ) (lower upper : Fin n → Fin (m + 1)),
      (∀ i, lower i ≤ upper i) →
      (∑ s ∈ (univ : Finset (Fin n)).powersetCard k,
        fullRookCount (m := m) s fun i r => (lower i).val ≤ r.val ∧ r.val < (upper i).val) =
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ t ∈ (univ : Finset s).powerset, (-1 : ℤ) ^ t.card *
          fullRookCount (m := m) s fun i r =>
            r.val < (if i ∈ t then lower i else upper i).val := by
  sorry

end OMA.S_mo_193710
