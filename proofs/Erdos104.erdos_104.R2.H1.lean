import OMAReductions.R_Erdos104_erdos_104_R2

-- Step Erdos104.erdos_104.R2.H1: hypothesis H1 of reduction Erdos104.erdos_104.R2
-- Credit: @ehsanmok

open EuclideanGeometry
open scoped Classical

namespace OMA.E104R2H1

theorem three_centres {p q c1 c2 c : ℝ²} (hpq : p ≠ q) (h12 : c1 ≠ c2)
    (hp1 : dist p c1 = 1) (hq1 : dist q c1 = 1) (hp2 : dist p c2 = 1) (hq2 : dist q c2 = 1)
    (hp : dist p c = 1) (hq : dist q c = 1) : c = c1 ∨ c = c2 := by
  have hd : Module.finrank ℝ ℝ² = 2 := by simp
  exact eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd (r₁ := 1) (r₂ := 1) hpq h12
    (by rw [dist_comm]; exact hp1) (by rw [dist_comm]; exact hp2) (by rw [dist_comm]; exact hp)
    (by rw [dist_comm]; exact hq1) (by rw [dist_comm]; exact hq2) (by rw [dist_comm]; exact hq)

theorem pair_finite {p q : ℝ²} (hpq : p ≠ q) :
    {c : ℝ² | dist p c = 1 ∧ dist q c = 1}.Finite := by
  by_contra hinf
  have hnt := (Set.not_finite.mp hinf).nontrivial
  obtain ⟨c1, hc1, c2, hc2, h12⟩ := hnt
  obtain ⟨c, hc, hcn⟩ := ((Set.not_finite.mp hinf).sdiff (Set.toFinite {c1, c2})).nonempty
  rcases three_centres hpq h12 hc1.1 hc1.2 hc2.1 hc2.2 hc.1 hc.2 with h | h
  · exact hcn (by simp [h])
  · exact hcn (by simp [h])

theorem centres_finite (P : Finset ℝ²) :
    {c : ℝ² | 3 ≤ (P.filter (fun p => dist p c = 1)).card}.Finite := by
  apply Set.Finite.subset (Set.Finite.biUnion (P.offDiag.finite_toSet)
    (fun x hx => pair_finite (Finset.mem_offDiag.mp hx).2.2))
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (P.filter (fun p => dist p c = 1)).card)
  simp only [Finset.mem_filter] at ha hb
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_offDiag]
  exact ⟨(a, b), ⟨ha.1, hb.1, hab⟩, ha.2, hb.2⟩

end OMA.E104R2H1

open OMA.E104R2H1

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R2.H1 := by
  unfold OMA.R_Erdos104_erdos_104_R2.H1
  intro P
  set C := (centres_finite P).toFinset with hCdef
  have hmemC : ∀ c, c ∈ C ↔ 3 ≤ (P.filter (fun p => dist p c = 1)).card := by
    intro c; simp [hCdef]
  -- pair multiplicity
  have hpair : ∀ p1 p2 : ℝ², p1 ≠ p2 →
      (C.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2 := by
    intro p1 p2 hne
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
    simp only [Finset.mem_filter] at ha hb hc
    rcases three_centres hne hab ha.2.1 ha.2.2 hb.2.1 hb.2.2 hc.2.1 hc.2.2 with h | h
    · exact hac h.symm
    · exact hbc h.symm
  refine ⟨C, ?_, fun c hc => (hmemC c).mp hc, fun p1 _ p2 _ hne => hpair p1 p2 hne, ?_, ?_⟩
  · -- unitCircleCount
    unfold Erdos104.unitCircleCount
    rw [← Set.ncard_coe_finset C]
    apply Set.ncard_le_ncard_of_injOn Sphere.center
    · rintro s ⟨hr, h3⟩
      rw [Finset.mem_coe, hmemC]
      have : {p ∈ (P : Set ℝ²) | p ∈ s} = ↑(P.filter (fun p => dist p s.center = 1)) := by
        ext p; simp [mem_sphere, hr]
      rw [this, Set.ncard_coe_finset] at h3
      exact h3
    · rintro s1 ⟨hr1, _⟩ s2 ⟨hr2, _⟩ h
      exact Sphere.ext h (hr1.trans hr2.symm)
  · -- packing
    have hsum : ∑ x ∈ P.offDiag, (C.filter (fun c => dist x.1 c = 1 ∧ dist x.2 c = 1)).card
        = ∑ c ∈ C, ((P.filter (fun p => dist p c = 1)).offDiag).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp [Finset.mem_offDiag]
      tauto
    have hle : ∑ x ∈ P.offDiag, (C.filter (fun c => dist x.1 c = 1 ∧ dist x.2 c = 1)).card
        ≤ P.offDiag.card * 2 := by
      have := Finset.sum_le_card_nsmul P.offDiag
        (fun x => (C.filter (fun c => dist x.1 c = 1 ∧ dist x.2 c = 1)).card) 2
        (fun x hx => hpair x.1 x.2 (Finset.mem_offDiag.mp hx).2.2)
      simpa [smul_eq_mul] using this
    have hge : C.card * 6 ≤ ∑ c ∈ C, ((P.filter (fun p => dist p c = 1)).offDiag).card := by
      have key : ∀ c ∈ C, 6 ≤ ((P.filter (fun p => dist p c = 1)).offDiag).card := by
        intro c hc
        rw [Finset.offDiag_card]
        have h3 := (hmemC c).mp hc
        set d := (P.filter (fun p => dist p c = 1)).card
        have : 3 * 3 ≤ d * d := Nat.mul_le_mul h3 h3
        have : 3 * d ≤ d * d := Nat.mul_le_mul_right d h3
        omega
      have := Finset.card_nsmul_le_sum C
        (fun c => ((P.filter (fun p => dist p c = 1)).offDiag).card) 6 key
      simpa [smul_eq_mul] using this
    rw [Finset.offDiag_card] at hle
    have hm : P.card * (P.card - 1) = P.card * P.card - P.card := by
      rw [Nat.mul_sub_one]
    omega
  · -- star cap
    intro p hp
    have hsum : ∑ q ∈ P.erase p, (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card
        = ∑ c ∈ C, ((P.erase p).filter (fun q => dist p c = 1 ∧ dist q c = 1)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have hle : ∑ q ∈ P.erase p, (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card
        ≤ (P.erase p).card * 2 := by
      have := Finset.sum_le_card_nsmul (P.erase p)
        (fun q => (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card) 2
        (fun q hq => hpair p q (Finset.ne_of_mem_erase hq).symm)
      simpa [smul_eq_mul] using this
    have hge : (C.filter (fun c => dist p c = 1)).card * 2 ≤
        ∑ c ∈ C, ((P.erase p).filter (fun q => dist p c = 1 ∧ dist q c = 1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro c hc
      split_ifs with hpc
      · have h3 := (hmemC c).mp hc
        have heq : (P.erase p).filter (fun q => dist p c = 1 ∧ dist q c = 1)
            = (P.filter (fun q => dist q c = 1)).erase p := by
          ext q; simp [hpc, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_of_mem (by simp [hp, hpc])]
        omega
      · simp
    rw [Finset.card_erase_of_mem hp] at hle
    omega
