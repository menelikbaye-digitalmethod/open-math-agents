import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

lemma oma_h1_line_card_le {T : Finset ℝ²} (hNC : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (T.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hNC (S : Set ℝ²) (fun x hx => (Finset.mem_filter.mp (hS hx)).1) S.finite_toSet
    (by rw [Set.ncard_coe_finset, hcard])
  have hcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    have hp := collinear_pair ℝ a b
    unfold Collinear at hp ⊢
    show Module.rank ℝ (affineSpan ℝ {a, b}).direction ≤ 1
    rw [direction_affineSpan]
    exact hp
  exact hcol.subset (fun x hx => (Finset.mem_filter.mp (hS hx)).2)

lemma oma_h1_fiber_le {T B : Finset ℝ²} (hNC : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (q : ℝ² × ℝ²) (hq : q ∈ B.offDiag) :
    ((T \ B).filter (fun p => p ∈ line[ℝ, q.1, q.2])).card ≤ 2 := by
  obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hq
  have hsub : insert q.1 (insert q.2 ((T \ B).filter (fun p => p ∈ line[ℝ, q.1, q.2])))
      ⊆ T.filter (fun p => p ∈ line[ℝ, q.1, q.2]) := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact Finset.mem_filter.mpr ⟨hBT h1, left_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr ⟨hBT h2, right_mem_affineSpan_pair ℝ _ _⟩
    · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx1).1, hx2⟩
  have hc := (Finset.card_le_card hsub).trans (oma_h1_line_card_le hNC q.1 q.2)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] at hc
  · omega
  · intro hm
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 h2
  · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff, not_or]
    exact ⟨hne, fun h => h.1.2 h1⟩

lemma oma_h1_fiber_ge {B : Finset ℝ²} (p : ℝ²)
    (hp : ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    4 ≤ (B.offDiag.filter (fun q => p ∈ line[ℝ, q.1, q.2])).card := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hl, hpab, hpcd⟩ := hp
  have hba : line[ℝ, b, a] = line[ℝ, a, b] := by rw [Set.pair_comm]
  have hdc : line[ℝ, d, c] = line[ℝ, c, d] := by rw [Set.pair_comm]
  have hsub : ({(a, b), (b, a), (c, d), (d, c)} : Finset (ℝ² × ℝ²))
      ⊆ B.offDiag.filter (fun q => p ∈ line[ℝ, q.1, q.2]) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, hpab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩, by rw [hba]; exact hpab⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hc, hd, hcd⟩, hpcd⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hd, hc, hcd.symm⟩, by rw [hdc]; exact hpcd⟩
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  have n1 : (a, b) ≠ (c, d) := fun h => hl (by obtain ⟨h1, h2⟩ := Prod.mk.inj h; subst h1 h2; first | rfl | rw [Set.pair_comm])
  have n2 : (a, b) ≠ (d, c) := fun h => hl (by obtain ⟨h1, h2⟩ := Prod.mk.inj h; subst h1 h2; first | rfl | rw [Set.pair_comm])
  have n3 : (b, a) ≠ (c, d) := fun h => hl (by obtain ⟨h1, h2⟩ := Prod.mk.inj h; subst h1 h2; first | rfl | rw [Set.pair_comm])
  have n4 : (b, a) ≠ (d, c) := fun h => hl (by obtain ⟨h1, h2⟩ := Prod.mk.inj h; subst h1 h2; first | rfl | rw [Set.pair_comm])
  have n5 : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
  have n6 : (c, d) ≠ (d, c) := fun h => hcd (Prod.mk.inj h).1
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact n6
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n3, n4⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n5, n1, n2⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro T B hNC hBT hgen
  have key := Finset.card_mul_le_card_mul (s := T \ B) (t := B.offDiag) (m := 4) (n := 2)
    (fun (p : ℝ²) (q : ℝ² × ℝ²) => p ∈ line[ℝ, q.1, q.2])
    (fun p hp => by
      simp only [Finset.bipartiteAbove]
      have hp' := Finset.mem_sdiff.mp hp
      rcases hgen p hp'.1 with hB | hex
      · exact absurd hB hp'.2
      · exact oma_h1_fiber_ge p hex)
    (fun q hq => by simp only [Finset.bipartiteBelow]; exact oma_h1_fiber_le hNC hBT q hq)
  rw [Finset.offDiag_card] at key
  have hoff : B.card * B.card - B.card = B.card * (B.card - 1) := by
    rw [Nat.mul_sub_one]
  rw [hoff] at key
  omega
