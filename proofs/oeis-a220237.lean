import OMAStatements.S_oeis_a220237

namespace OMA.S_oeis_a220237

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < collatzStep^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', collatzStep]
    split
    · rename_i heven
      obtain ⟨m, hm⟩ := heven
      omega
    · omega

private theorem head_eq_one {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·))
    (hpos : ∀ a ∈ xs, 0 < a) (hone : 1 ∈ xs) : xs[0]? = some 1 := by
  cases xs with
  | nil => simp at hone
  | cons a tail =>
    rcases List.mem_cons.mp hone with rfl | htail
    · rfl
    · have hle : a ≤ 1 := (List.pairwise_cons.mp hs).1 1 htail
      have ha : 1 ≤ a := hpos a (List.mem_cons_self)
      rw [Nat.le_antisymm hle ha]
      rfl

end OMA.S_oeis_a220237

open OMA.S_oeis_a220237 in
theorem OMA.solution : type_of% @OMA.S_oeis_a220237.main := by
  intro hCollatz n hn
  have h := hCollatz n hn
  have hone : 1 ∈ trajectory n h := by
    exact List.mem_map.mpr ⟨Nat.find h, List.mem_range.mpr (Nat.lt_succ_self _), Nat.find_spec h⟩
  have hpos : ∀ a ∈ trajectory n h, 0 < a := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
    exact iterate_pos hn k
  rw [T, if_pos ⟨hn, le_rfl⟩, row, dif_pos h]
  change ((trajectory n h).mergeSort (· ≤ ·))[0]? = some 1
  exact head_eq_one List.sortedLE_mergeSort.pairwise
    (fun a ha => hpos a (List.mem_mergeSort.mp ha)) (List.mem_mergeSort.mpr hone)
