import OMAStatements.S_oeis_a350455

open OMA.S_oeis_a350455 in
theorem OMA.solution : type_of% @OMA.S_oeis_a350455.main := by
  intro goldbach n hn
  have heven : Even (2 * n) := ⟨n, by omega⟩
  obtain ⟨a, b, ha, hb, hab⟩ := goldbach (2 * n) (by omega) heven
  have orderedPair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 2 * n := by
    rcases le_total a b with h | h
    · exact ⟨a, b, ha, hb, h, hab⟩
    · exact ⟨b, a, hb, ha, h, (Nat.add_comm b a).trans hab⟩
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := orderedPair
  have hp_min : 2 ≤ p := hp.two_le
  have hother : (2 * n - p).Prime := by
    have heq : 2 * n - p = q := by omega
    exact heq.symm ▸ hq
  have hmem : p * (2 * n - p) ∈ row n := by
    unfold row
    refine List.mem_filterMap.mpr ⟨p, List.mem_range'_1.mpr ⟨hp_min, by omega⟩, ?_⟩
    rw [if_pos (And.intro hp hother)]
  exact List.ne_nil_of_mem hmem
