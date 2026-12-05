import OMAStatements.S_oeis_a387030

namespace OMA.S_oeis_a387030

private def isGap (pair : ℕ × ℕ) : Bool :=
  decide (2 * pair.1 < pair.2)

/-- The current segment contributes one block, and every subsequent gap
contributes one more. The completed segments contribute the accumulator length. -/
private theorem splitLoop_length (xs : List ℕ) (d : ℕ)
    (current : List ℕ) (completed : List (List ℕ)) :
    (List.splitBy.loop (fun d e : ℕ => decide (e ≤ 2 * d)) xs d current completed).length =
      completed.length + 1 + ((d :: xs).zip xs).countP isGap := by
  induction xs generalizing d current completed with
  | nil => simp [List.splitBy.loop]
  | cons e xs ih =>
    by_cases h : e ≤ 2 * d
    · simp [List.splitBy.loop, h, ih, isGap, Nat.not_lt.mpr h]
    · have hgap : 2 * d < e := Nat.lt_of_not_ge h
      simp only [List.splitBy.loop, h, decide_false, List.zip_cons_cons,
        List.countP_cons, isGap, hgap, decide_true, if_true]
      rw [ih]
      simp only [List.length_cons]
      omega

/-- A consecutive pair of a sorted list has no list member strictly between its entries. -/
private theorem no_between {l : List ℕ} (hs : l.Pairwise (· ≤ ·))
    {d e z : ℕ} (hp : (d, e) ∈ l.zip l.tail) (hz : z ∈ l)
    (hdz : d < z) (hze : z < e) : False := by
  induction l generalizing d e z with
  | nil => simp at hp
  | cons a l ih =>
    cases l with
    | nil => simp at hp
    | cons b rest =>
      rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
      have ⟨ha, hsTail⟩ := List.pairwise_cons.mp hs
      rcases hp with hp | hp
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (lt_irrefl _) hdz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (lt_irrefl _) hze
        exact not_lt_of_ge ((List.pairwise_cons.mp hsTail).1 _ hz) hze
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact (not_lt_of_ge (ha _ (List.of_mem_zip hp).1)) hdz
        exact ih hsTail hp hz hdz hze

private theorem gap_iff_odd_upper {n d e : ℕ}
    (hp : (d, e) ∈ (sortedDivisors n).zip (sortedDivisors n).tail) :
    2 * d < e ↔ Odd e ∧ 2 * d ≤ e := by
  constructor
  · intro h
    refine ⟨Nat.not_even_iff_odd.mp ?_, h.le⟩
    rintro ⟨half, hhalf⟩
    have heMem : e ∈ n.divisors := by
      simpa only [sortedDivisors, Finset.mem_sort] using
        (List.tail_subset (sortedDivisors n) (List.of_mem_zip hp).2)
    have heDiv := Nat.mem_divisors.mp heMem
    have hhalfDiv : half ∣ e := ⟨2, by omega⟩
    have hhalfMem : half ∈ sortedDivisors n := by
      simpa only [sortedDivisors, Finset.mem_sort] using
        (Nat.mem_divisors.mpr ⟨hhalfDiv.trans heDiv.1, heDiv.2⟩)
    exact no_between (Finset.pairwise_sort n.divisors (· ≤ ·)) hp hhalfMem (by omega)
      (by omega)
  · rintro ⟨⟨k, hk⟩, h⟩
    omega

end OMA.S_oeis_a387030

open OMA.S_oeis_a387030 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387030.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hOne : 1 ∈ sortedDivisors n := by
    simpa only [sortedDivisors, Finset.mem_sort] using (Nat.one_mem_divisors.mpr hn0)
  have hCount :
      ((sortedDivisors n).zip (sortedDivisors n).tail).countP isGap =
      ((sortedDivisors n).zip (sortedDivisors n).tail).countP
        (fun p => decide (Odd p.2 ∧ 2 * p.1 ≤ p.2)) := by
    apply List.countP_congr
    rintro ⟨d, e⟩ hp
    simpa [isGap] using gap_iff_odd_upper hp
  simp only [row, a237271, List.length_map, ← hCount]
  cases hDiv : sortedDivisors n with
  | nil => simp [hDiv] at hOne
  | cons d ds =>
    simp only [List.splitBy, List.tail_cons, splitLoop_length, List.length_nil, Nat.zero_add]
