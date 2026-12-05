import OMAStatements.S_oeis_a234316

open OMA.S_oeis_a234316

theorem OMA.solution : type_of% @OMA.S_oeis_a234316.main := by
  intro hG n hn
  obtain ⟨p, q, hp, hq, hpq⟩ := hG n hn
  unfold row
  rw [Finset.length_sort]
  refine Finset.card_pos.mpr ?_
  by_cases hle : p ≤ q
  · refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq, ?_⟩⟩
    have : 2 * n - q = p := by omega
    rwa [this]
  · refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp, ?_⟩⟩
    have : 2 * n - p = q := by omega
    rwa [this]
