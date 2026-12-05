import OMAStatements.S_arxiv_2003_14233

open Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14233.main := by
  intro G grundy bchrom
  classical
  constructor
  · rintro ⟨f, hf⟩ s hs
    apply tendsto_atTop.2
    intro k
    let M := (Finset.range k).sup f
    filter_upwards [tendsto_atTop.1 hs (M + 1)] with n hn
    by_contra! h
    have hsup : f (bchrom (s n)) ≤ M :=
      Finset.le_sup (Finset.mem_range.2 h)
    have := hf (s n)
    omega
  · intro h
    have hb (k : ℕ) : ∃ m, ∀ g, bchrom g = k → grundy g ≤ m := by
      by_contra! H
      choose s hs using H
      have hg : Tendsto (fun n => grundy (s n)) atTop atTop := by
        apply tendsto_atTop.2
        intro k
        filter_upwards [eventually_ge_atTop k] with n hn
        exact hn.trans (hs n).2.le
      have ht := tendsto_atTop.1 (h s hg) (k + 1)
      obtain ⟨n, hn⟩ := ht.exists
      rw [(hs n).1] at hn
      omega
    choose f hf using hb
    exact ⟨f, fun g => hf (bchrom g) g rfl⟩
