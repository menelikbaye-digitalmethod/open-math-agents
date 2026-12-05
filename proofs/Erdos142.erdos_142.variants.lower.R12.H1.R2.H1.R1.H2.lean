import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1

/-! Translating a fullest block into the first interval. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1.H2 := by
  classical
  intro k M B hM hB S hS hfree
  let f := fun x : ℕ => (x - 1) / M
  let block := fun j : ℕ => S.filter (fun x => f x = j)
  have maps (x : ℕ) (hx : x ∈ S) : f x ∈ Finset.range B := by
    have := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr (by omega))
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range B)
    (fun i => (block i).card) ⟨0, Finset.mem_range.mpr hB⟩
  have total : (∑ i ∈ Finset.range B, (block i).card) = S.card := by
    dsimp [block]
    rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_eq_self.mpr maps]
  let c := j * M
  have bounds {x : ℕ} (hx : x ∈ block j) : c < x ∧ x ≤ c + M := by
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hx
    have := Finset.mem_Icc.mp (hS hs)
    change (x - 1) / M = j at he
    have lo := (Nat.le_div_iff_mul_le hM).mp he.ge
    have hi := (Nat.div_lt_iff_lt_mul hM).mp (show (x-1)/M < j+1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hi
    dsimp [c]
    omega
  let A := (block j).image (fun x => x - c)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := bounds hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro t ht hp
    obtain ⟨a, d, hc, he⟩ := hp
    let g := fun x : ℕ => c + x
    have hg : Function.Injective g := fun _ _ h => Nat.add_left_cancel h
    apply hfree (g '' t)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, eq⟩ := Finset.mem_image.mp (ht hx)
      have := bounds hz
      have eg : g x = z := by dsimp [g]; omega
      rw [eg]
      exact (Finset.mem_filter.mp hz).1
    · refine ⟨c + a, d, ?_, ?_⟩
      · rw [← hc]
        exact ENat.card_congr (Equiv.Set.image g t hg).symm
      · rw [he]
        ext x
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨i, hi, Nat.add_assoc _ _ _⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨_, ⟨i, hi, rfl⟩, (Nat.add_assoc _ _ _).symm⟩
  · have hcard : A.card = (block j).card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy eq
      have := bounds hx
      have := bounds hy
      dsimp at eq
      omega
    rw [hcard, ← total]
    exact (Finset.sum_le_sum hmax).trans_eq (by simp)
