import OMAStatements.S_oeis_a332886

open OMA.S_oeis_a332886

lemma partition_number_gt_one {n : ℕ} (hn : 1 < n) : 1 < p n := by
  let ones : Nat.Partition n :=
    ⟨Multiset.replicate n 1, fun hi => by rw [Multiset.eq_of_mem_replicate hi]; decide,
      by simp⟩
  apply Fintype.one_lt_card_iff.mpr
  refine ⟨Nat.Partition.indiscrete n, ones, ?_⟩
  intro heq
  have h := congrArg (fun q : Nat.Partition n => q.parts.card) heq
  have hn0 : n ≠ 0 := by omega
  apply (ne_of_lt hn)
  simpa [Nat.Partition.indiscrete_parts hn0, ones] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332886.main) := by
  intro h
  obtain ⟨n, hn, hlarge⟩ := (h 1 le_rfl).exists_gt 1
  change a n = 1 at hn
  have hp := partition_number_gt_one hlarge
  have hf := (Set.finite_Iic (p n)).subset
    (fun v (hv : (∃ k, v = p k) ∧ v ∣ p n) => Nat.le_of_dvd (by omega) hv.2)
  exact (ne_of_gt ((Set.one_lt_ncard hf).2
    ⟨1, ⟨⟨0, Fintype.card_unique.symm⟩, one_dvd _⟩,
      p n, ⟨⟨n, rfl⟩, dvd_refl _⟩, ne_of_lt hp⟩)) hn
