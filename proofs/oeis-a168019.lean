import OMAStatements.S_oeis_a168019
open Finset Nat Multiset

open OMA.S_oeis_a168019 in
theorem OMA.solution : type_of% @OMA.S_oeis_a168019.main := by
  intro n k
  unfold A
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m k.succ_pos, ← Finset.card_univ]
    symm
    refine card_bij (fun p _ => ⟨p.parts.map ((k + 1) * ·),
      fun hi => by obtain ⟨j, hj, rfl⟩ := mem_map.1 hi; exact mul_pos k.succ_pos (p.parts_pos hj),
      by rw [sum_map_mul_left, map_id', p.parts_sum]⟩) (by simp)
      (fun p _ q _ h => Nat.Partition.ext (Multiset.map_injective
        (fun a b => Nat.eq_of_mul_eq_mul_left k.succ_pos) (congrArg Nat.Partition.parts h))) fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have e : q.parts.map (fun j => (k + 1) * (j / (k + 1))) = q.parts :=
      (Multiset.map_congr rfl fun j hj => Nat.mul_div_cancel' (hq j hj)).trans (Multiset.map_id' _)
    refine ⟨⟨q.parts.map (· / (k + 1)), fun hi => by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      exact div_pos (le_of_dvd (q.parts_pos hj) (hq j hj)) k.succ_pos, ?_⟩,
      Finset.mem_univ _, Nat.Partition.ext ((Multiset.map_map _ _ _).trans e)⟩
    have := congrArg sum e
    rw [sum_map_mul_left, q.parts_sum] at this
    exact Nat.eq_of_mul_eq_mul_left k.succ_pos this
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p _ hp => h (p.parts_sum ▸ dvd_sum hp)
