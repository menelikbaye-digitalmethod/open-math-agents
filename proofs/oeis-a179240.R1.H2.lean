import OMAReductions.R_oeis_a179240_R1

open OMA.S_oeis_a179240

private lemma fareyRow_pos_len (m : ℕ) : 1 ≤ (fareyRow (m + 1)).length := by
  unfold fareyRow
  rw [List.length_map, Finset.length_sort]
  refine Finset.card_pos.mpr ⟨(0 : ℚ), ?_⟩
  rw [Finset.mem_image]
  refine ⟨(0, 1), ?_, by norm_num⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma fareyRow_mem_pos {m d : ℕ} (hd : d ∈ fareyRow m) : 1 ≤ d := by
  unfold fareyRow at hd
  rw [List.mem_map] at hd
  obtain ⟨q, _, rfl⟩ := hd
  exact q.den_pos

theorem OMA.solution : OMA.R_oeis_a179240_R1.H2 := by
  intro n
  unfold A006843
  set L : List ℕ := (List.range (n + 1 + 1)).flatMap (fun m => fareyRow (m + 1))
  have hlen : n + 1 ≤ L.length := by
    have hsum : L.length = ((List.range (n + 2)).map (fun m => (fareyRow (m + 1)).length)).sum := by
      simp [L, List.length_flatMap]
    rw [hsum]
    have hge : ∀ k : ℕ, k ≤ ((List.range k).map (fun m => (fareyRow (m + 1)).length)).sum := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have := fareyRow_pos_len k
        omega
    have := hge (n + 2)
    omega
  have hidx : n + 1 - 1 = n := by omega
  rw [hidx]
  have hlt : n < L.length := by omega
  have hget : L.getD n 0 = L[n] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [hget]
  have hmem : L[n] ∈ L := List.getElem_mem hlt
  rw [List.mem_flatMap] at hmem
  obtain ⟨m, _, hdm⟩ := hmem
  exact fareyRow_mem_pos hdm
