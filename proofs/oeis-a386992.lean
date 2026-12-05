import OMAStatements.S_oeis_a386992

open OMA.S_oeis_a386992

-- The split loop closes one block for each failed comparison and one at the end.
private theorem splitLoop_length (r : α → α → Bool) (tail : List α) (x : α)
    (current : List α) (finished : List (List α)) :
    (List.splitBy.loop r tail x current finished).length =
      finished.length + (1 + (x :: tail).consecutivePairs.countP (fun p => !r p.1 p.2)) := by
  induction tail generalizing x current finished with
  | nil => simp [List.splitBy.loop, List.consecutivePairs]
  | cons y tail ih =>
    change (List.splitBy.loop r (y :: tail) x current finished).length =
      finished.length + (1 + ((x, y) :: (y :: tail).consecutivePairs).countP
        (fun p => !r p.1 p.2))
    cases h : r x y <;>
      simp [List.splitBy.loop, h, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem largeGap_iff {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (sortedDivisors n).consecutivePairs) :
    2 * p.1 < p.2 ↔ Odd p.2 ∧ 2 * p.1 ≤ p.2 := by
  let ds := sortedDivisors n
  obtain ⟨i, hi, hp⟩ := List.mem_iff_getElem.mp hp
  have hi₀ : i < ds.length := List.lt_length_left_of_zip hi
  have hi₁ : i + 1 < ds.length := by
    have := List.lt_length_right_of_zip hi
    change i < ds.tail.length at this
    simp only [List.length_tail] at this
    omega
  have hpair : (ds[i], ds[i + 1]) = p := by
    simpa only [List.getElem_zip, List.getElem_tail] using hp
  rw [← hpair]
  change 2 * ds[i] < ds[i + 1] ↔ Odd ds[i + 1] ∧ 2 * ds[i] ≤ ds[i + 1]
  have hsorted : ds.Pairwise (· ≤ ·) := Finset.pairwise_sort n.divisors (· ≤ ·)
  have hmono : ∀ (j k : ℕ) (hj : j < ds.length) (hk : k < ds.length),
      j ≤ k → ds[j] ≤ ds[k] := by
    intro j k hj hk hjk
    exact hsorted.rel_get_of_le (a := ⟨j, hj⟩) (b := ⟨k, hk⟩) hjk
  constructor
  · intro hgap
    refine ⟨Nat.not_even_iff_odd.mp ?_, hgap.le⟩
    intro heven
    obtain ⟨d, hd⟩ := even_iff_exists_two_mul.mp heven
    have hy : ds[i + 1] ∈ n.divisors := (Finset.mem_sort _).mp (List.getElem_mem _)
    have hydvd := (Nat.mem_divisors.mp hy).1
    have hddvd : d ∣ n := dvd_trans ⟨2, by rw [hd, Nat.mul_comm]⟩ hydvd
    have hmem : d ∈ ds := (Finset.mem_sort _).mpr
      (Nat.mem_divisors.mpr ⟨hddvd, (Nat.mem_divisors.mp hy).2⟩)
    obtain ⟨j, hj, hjd⟩ := List.mem_iff_getElem.mp hmem
    -- A divisor strictly between two adjacent list entries is impossible.
    by_cases hjle : j ≤ i
    · have hle := hmono j i hj hi₀ hjle
      omega
    · have hle := hmono (i + 1) j hi₁ hj (by omega)
      omega
  · rintro ⟨hodd, hle⟩
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact hodd.not_two_dvd_nat ⟨ds[i], heq.symm⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a386992.main := by
  intro n hn
  have hmem : 1 ∈ sortedDivisors n := (Finset.mem_sort _).mpr
    (Nat.one_mem_divisors.mpr (by omega))
  have hlength : (denseBlocks n).length = 1 +
      (sortedDivisors n).consecutivePairs.countP (fun p => decide (2 * p.1 < p.2)) := by
    unfold denseBlocks
    cases hd : sortedDivisors n with
    | nil => simp [hd] at hmem
    | cons x tail =>
      rw [List.splitBy, splitLoop_length]
      simp only [List.length_nil, Nat.zero_add]
      congr 1
      apply List.countP_congr
      intro p _
      simp
  unfold row a237271
  rw [List.length_map, hlength]
  congr 1
  apply List.countP_congr
  intro p hp
  simpa only [decide_eq_true_eq] using largeGap_iff hp
