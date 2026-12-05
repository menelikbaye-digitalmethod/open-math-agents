import OMAStatements.S_oeis_a062282
import Mathlib

open OMA.S_oeis_a062282 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a062282.main := fun n => by
  rw [a, card_eq_sum_card_fiberwise (f := fixedPts) (t := range (n + 1))
    fun σ _ => mem_range.2 (Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp)))]
  refine sum_congr rfl fun k _ => ?_
  rw [filter_filter, T, chiEven]
  rcases Nat.even_or_odd k with hk | hk
  · rw [Nat.even_iff.1 hk, Nat.sub_zero, mul_one]
    exact congrArg card (filter_congr fun σ _ => ⟨And.right, fun h => ⟨h ▸ hk, h⟩⟩)
  · rw [Nat.odd_iff.1 hk, Nat.sub_self, mul_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun σ _ h => Nat.not_even_iff_odd.2 hk (h.2 ▸ h.1)
