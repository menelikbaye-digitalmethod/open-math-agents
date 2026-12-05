import OMAStatements.S_mo_210671

open Function MeasureTheory Set Finset OMA.S_mo_210671

theorem OMA.solution : type_of% @OMA.S_mo_210671.main := by
  classical
  intro Ω _ μ _ G T hG hT hpos hnon h x
  let E (n : ℕ) : Set Ω :=
    {ω | arrival G n ω ≤ T ω ∧ T ω < arrival G (n + 1) ω ∧ arrival G (n + 1) ω ≤ x}
  have harr (ω : Ω) : StrictMono (fun n => arrival G n ω) :=
    strictMono_nat_of_lt_succ fun n => by
      simp only [arrival, sum_range_succ]
      linarith [hpos n ω]
  have hfind (ω : Ω) (n : ℕ) :
      Nat.find (h ω) = n ↔ arrival G n ω ≤ T ω ∧ T ω < arrival G (n + 1) ω := by
    constructor
    · rintro rfl
      refine ⟨?_, Nat.find_spec (h ω)⟩
      generalize he : Nat.find (h ω) = k
      cases k with
      | zero => simpa [arrival] using hnon ω
      | succ k =>
        exact le_of_not_gt (Nat.find_min (h ω) (by omega : k < Nat.find (h ω)))
    · rintro ⟨hn, hs⟩
      refine le_antisymm (Nat.find_min' (h ω) hs) (le_of_not_gt fun hd => ?_)
      exact (not_lt_of_ge ((harr ω).monotone (by omega : Nat.find (h ω) + 1 ≤ n) |>.trans hn))
        (Nat.find_spec (h ω))
  have he (n : ℕ) (ω : Ω) : ω ∈ E n ↔ Nat.find (h ω) = n ∧ retainedGap G T h ω ≤ x := by
    change _ ∧ _ ∧ _ ↔ _
    constructor
    · rintro ⟨ha, hb, hc⟩
      have hf := (hfind ω n).2 ⟨ha, hb⟩
      exact ⟨hf, by simpa [retainedGap, hf] using hc⟩
    · rintro ⟨hf, hc⟩
      exact ⟨((hfind ω n).1 hf).1, ((hfind ω n).1 hf).2, by simpa [retainedGap, hf] using hc⟩
  have hset : {ω | retainedGap G T h ω ≤ x} = ⋃ n, E n := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, he]
    exact ⟨fun hw => ⟨_, rfl, hw⟩, fun ⟨_, _, hw⟩ => hw⟩
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (((he i ω).1 hi).1.symm.trans ((he j ω).1 hj).1)
  have hA (n : ℕ) : Measurable (arrival G n) :=
    Finset.measurable_sum _ fun j _ => hG j
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_le (hA n) hT).inter
      ((measurableSet_lt hT (hA (n + 1))).inter (measurableSet_le (hA (n + 1)) measurable_const))
  rw [hset, measure_iUnion hd hm]
