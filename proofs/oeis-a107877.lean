import OMAStatements.S_oeis_a107877

open OMA.S_oeis_a107877 in
lemma len_eq : ∀ r low high inc, low ≤ high + 1 →
    (subparts r low high inc).length = nested r (high + 1 - low) inc
  | 0, _, _, _, _ => rfl
  | r + 1, low, high, inc, h => by
    simp only [subparts, nested, List.length_flatMap, List.length_map]
    rw [← Finset.sum_range_reflect]
    change ((List.range _).map _).sum = (((List.range _).map _ : List ℕ) : Multiset ℕ).sum
    rw [Multiset.sum_coe]
    congr 1; apply List.map_congr_left; intro j hj
    rw [List.mem_range] at hj
    rw [len_eq r _ _ _ (by omega)]; congr 1; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a107877.main := fun n =>
  len_eq n 0 0 1 (by omega)
