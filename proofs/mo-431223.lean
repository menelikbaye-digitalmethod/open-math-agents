import OMAStatements.S_mo_431223

open OMA.S_mo_431223

theorem OMA.solution : type_of% @OMA.S_mo_431223.main := by
  classical
  intro n M k a
  dsimp only
  intro _
  let G := Equiv.Perm (Fin n)
  have member (σ : G) : σ.cycleType ∈ shapes n := by
    apply Finset.mem_image.mpr
    let p : Nat.Partition n := ⟨σ.partition.parts, σ.partition.parts_pos, by simpa using σ.partition.parts_sum⟩
    refine ⟨p, Finset.mem_univ _, ?_⟩
    simpa [p] using (Equiv.Perm.filter_parts_partition_eq_cycleType (σ := σ))
  have obs (σ : G) : σ.partition.parts.filter (· ≤ M) = observed n M σ.cycleType := by
    simp [observed, Equiv.Perm.parts_partition, Equiv.Perm.sum_cycleType]
  have total (t : Finset (Multiset ℕ)) :
      (Finset.univ.filter (fun σ : G => σ.cycleType ∈ t)).card =
      ∑ s ∈ t, classSize n s := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    apply Finset.sum_congr rfl
    intro s _
    simpa [G, classSize] using Equiv.Perm.card_of_cycleType (Fin n) s
  congr 1
  · congr 1
    rw [← total]
    congr 1
    ext σ
    simp [member, obs, and_assoc]
  · congr 1
    rw [← total]
    congr 1
    ext σ
    simp [member, obs]
