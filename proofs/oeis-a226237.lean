import OMAStatements.S_oeis_a226237

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a226237

theorem solution_proof :
    (∀ m : ℕ, 4 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = m) ↔
      (∀ n : ℕ, 2 < n → 0 < a n) := by
  constructor
  · intro hg n hn
    obtain ⟨p, q, hp, hq, _, _, hsum⟩ := hg (2 * n) (by omega) ⟨n, by omega⟩
    let pq : ℕ × ℕ := (min p q, max p q)
    have hmem : pq ∈ partitions n := by
      simp only [partitions, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_range, pq]
      refine ⟨⟨by omega, by omega⟩, min_le_max, ?_, ?_, by omega⟩
      · by_cases h : p ≤ q
        · simpa [min_eq_left h] using hp
        · simpa [min_eq_right (le_of_not_ge h)] using hq
      · by_cases h : p ≤ q
        · simpa [max_eq_right h] using hq
        · simpa [max_eq_left (le_of_not_ge h)] using hp
    have hpos : 0 < pq.1 + pq.2 := by simp [pq]; omega
    unfold a
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun x : ℕ × ℕ => x.1 + x.2) (fun _ _ => Nat.zero_le _) hmem)
  · intro ha m hm hev
    obtain ⟨n, rfl⟩ := hev
    have hn : 2 < n := by omega
    have hpos : 0 < a n := ha n hn
    have hne : (partitions n).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [a, hempty] at hpos
    obtain ⟨⟨p, q⟩, hmem⟩ := hne
    simp [partitions] at hmem
    rcases hmem with ⟨_, hle, hp, hq, hsum⟩
    have hp_odd : Odd p := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · have hq_even : Even q := ⟨n - 1, by omega⟩
        rcases hq.eq_two_or_odd with rfl | hqodd
        · omega
        · omega
      · exact Nat.odd_iff.mpr hodd
    have hq_odd : Odd q := by
      rcases hq.eq_two_or_odd with rfl | hodd
      · omega
      · exact Nat.odd_iff.mpr hodd
    exact ⟨p, q, hp, hq, hp_odd, hq_odd, by omega⟩

end OMA.S_oeis_a226237

theorem OMA.solution : type_of% @OMA.S_oeis_a226237.main :=
  OMA.S_oeis_a226237.solution_proof
