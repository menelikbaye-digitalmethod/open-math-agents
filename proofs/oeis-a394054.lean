import OMAStatements.S_oeis_a394054

namespace OMA.S_oeis_a394054

/-- Every failed comparison in the remaining list adds one block. -/
private theorem splitLoop_length (a : ℕ) (rest current : List ℕ)
    (finished : List (List ℕ)) :
    (List.splitBy.loop (fun x y => decide (y ≤ 2 * x)) rest a current finished).length =
      finished.length + 1 +
        ((a :: rest).zip rest).countP (fun (x, y) => decide (2 * x < y)) := by
  induction rest generalizing a current finished with
  | nil => simp [List.splitBy.loop]
  | cons b rest ih =>
      by_cases h : b ≤ 2 * a
      · have hgap : ¬ 2 * a < b := Nat.not_lt.mpr h
        simp [List.splitBy.loop, h, hgap, ih]
      · have hgap : 2 * a < b := Nat.lt_of_not_ge h
        simp [List.splitBy.loop, h, hgap, ih]
        omega

/-- A consecutive pair in an increasing list has no list element between it. -/
private theorem adjacent_bounds {ds : List ℕ} (hs : ds.Pairwise (· ≤ ·))
    {a b : ℕ} (hp : (a, b) ∈ ds.zip ds.tail) :
    b ∈ ds ∧ ∀ z ∈ ds, z ≤ a ∨ b ≤ z := by
  induction ds with
  | nil => simp at hp
  | cons x xs ih =>
      cases xs with
      | nil => simp at hp
      | cons y ys =>
          have hx := List.pairwise_cons.mp hs
          change (a, b) ∈ (x, y) :: (y :: ys).zip ys at hp
          rcases List.mem_cons.mp hp with h | h
          · cases h
            refine ⟨by simp, ?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inl le_rfl
            · rcases List.mem_cons.mp hz with rfl | hz
              · exact Or.inr le_rfl
              · exact Or.inr (List.rel_of_pairwise_cons hx.2 hz)
          · obtain ⟨hb, bounds⟩ := ih hx.2 h
            refine ⟨List.mem_cons_of_mem _ hb, ?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · have ha := (List.of_mem_zip h).1
              exact Or.inl (hx.1 _ ha)
            · exact bounds z hz

/-- A strict gap cannot end at an even divisor since its half would lie inside the gap. -/
private theorem gap_iff_odd_upper {m a b : ℕ} (hm : m ≠ 0)
    (hp : (a, b) ∈ (sortedDivisors m).zip (sortedDivisors m).tail) :
    2 * a < b ↔ Odd b ∧ 2 * a ≤ b := by
  have sorted : (sortedDivisors m).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  obtain ⟨hb, bounds⟩ := adjacent_bounds sorted hp
  have hbmem : b ∈ m.divisors := by
    simpa only [sortedDivisors, Finset.mem_sort] using hb
  have hbpos := Nat.pos_of_mem_divisors hbmem
  rw [Nat.odd_iff]
  constructor
  · intro hgap
    refine ⟨?_, Nat.le_of_lt hgap⟩
    by_contra hodd
    have hhalf : b / 2 ∣ b := ⟨2, by omega⟩
    have hmem : b / 2 ∈ sortedDivisors m := by
      simpa only [sortedDivisors, Finset.mem_sort] using
        Nat.mem_divisors.mpr ⟨dvd_trans hhalf (Nat.dvd_of_mem_divisors hbmem), hm⟩
    rcases bounds (b / 2) hmem with h | h <;> omega
  · rintro ⟨hodd, hle⟩
    omega

private theorem block_count_eq_part_count {m : ℕ} (hm : m ≠ 0) :
    (denseBlocks m).length = symmetricPartCount m := by
  let ds := sortedDivisors m
  have hcount :
      (ds.zip ds.tail).countP (fun (a, b) => decide (2 * a < b)) =
      (ds.zip ds.tail).countP (fun (a, b) => decide (Odd b ∧ 2 * a ≤ b)) := by
    apply List.countP_congr
    rintro ⟨a, b⟩ hp
    simpa only [decide_eq_true_eq] using gap_iff_odd_upper hm hp
  have hone : 1 ∈ ds := by
    simpa only [ds, sortedDivisors, Finset.mem_sort] using Nat.one_mem_divisors.mpr hm
  have hlength :
      (ds.splitBy fun a b => decide (b ≤ 2 * a)).length =
        1 + (ds.zip ds.tail).countP (fun (a, b) => decide (2 * a < b)) := by
    cases hd : ds with
    | nil => simp [hd] at hone
    | cons a rest => simpa [List.splitBy] using splitLoop_length a rest [] []
  change (ds.splitBy fun a b => decide (b ≤ 2 * a)).length =
    1 + (ds.zip ds.tail).countP (fun (a, b) => decide (Odd b ∧ 2 * a ≤ b))
  rw [hlength, hcount]

end OMA.S_oeis_a394054

open OMA.S_oeis_a394054 in
theorem OMA.solution : type_of% @OMA.S_oeis_a394054.main := by
  intro n k _ _ _
  unfold T
  congr 1
  apply Finset.filter_congr
  intro m hm
  have hpositive := (Finset.mem_Icc.mp hm).1
  rw [block_count_eq_part_count (Nat.ne_of_gt hpositive)]
