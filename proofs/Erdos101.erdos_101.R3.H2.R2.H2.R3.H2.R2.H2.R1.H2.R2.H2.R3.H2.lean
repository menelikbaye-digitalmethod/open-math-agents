import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R2.H2.R3.H2

Steiner pair-packing bound for four-point lines: each four-point line contributes 12 ordered
distinct pairs to `V.offDiag`, and distinct lines contribute disjoint pair sets.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma line_eq_of_mem_pair {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  apply le_antisymm hle
  intro r hr
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp hq hr ⊢
  obtain ⟨tp, htp⟩ := hp
  obtain ⟨tq, htq⟩ := hq
  obtain ⟨tr, htr⟩ := hr
  have hne : tq - tp ≠ 0 := by
    intro h0
    have hteq : tp = tq := by linarith
    apply hpq
    rw [← htp, ← htq, hteq]
  refine ⟨(tr - tp) / (tq - tp), ?_⟩
  ext i
  have hp_i : p i = (1 - tp) * a i + tp * b i := by
    have := congrArg (fun v : ℝ² => v i) htp.symm
    simpa [AffineMap.lineMap_apply_module] using this
  have hq_i : q i = (1 - tq) * a i + tq * b i := by
    have := congrArg (fun v : ℝ² => v i) htq.symm
    simpa [AffineMap.lineMap_apply_module] using this
  have hr_i : r i = (1 - tr) * a i + tr * b i := by
    have := congrArg (fun v : ℝ² => v i) htr.symm
    simpa [AffineMap.lineMap_apply_module] using this
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hp_i, hq_i, hr_i]
  field_simp [hne]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R3.H2 := by
  intro V G hG
  have hsub : G.biUnion (fun L => (V.filter (fun p => p ∈ L)).offDiag) ⊆ V.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hdisj : (G : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (V.filter (fun p => p ∈ L)).offDiag) := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    apply hne
    obtain ⟨hp₁, hq₁, hpqne⟩ := Finset.mem_offDiag.mp hpq₁
    obtain ⟨hp₂, hq₂, _⟩ := Finset.mem_offDiag.mp hpq₂
    rcases (hG L₁ hL₁).1 with ⟨a₁, _, b₁, _, _, rfl⟩
    rcases (hG L₂ hL₂).1 with ⟨a₂, _, b₂, _, _, rfl⟩
    have h1 := line_eq_of_mem_pair hpqne (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hq₁).2
    have h2 := line_eq_of_mem_pair hpqne (Finset.mem_filter.mp hp₂).2 (Finset.mem_filter.mp hq₂).2
    rw [← h1, ← h2]
  have hcard12 : ∀ L ∈ G, ((V.filter (fun p => p ∈ L)).offDiag).card = 12 := by
    intro L hL
    have hcoe : ((V.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
        (↑L : Set ℝ²) ∩ (V : Set ℝ²) := by
      ext x
      simp [Set.mem_inter_iff, and_comm]
    have hnc := (hG L hL).2
    rw [← hcoe, Set.ncard_coe_finset] at hnc
    rw [Finset.offDiag_card, hnc]
  have hbi : (G.biUnion (fun L => (V.filter (fun p => p ∈ L)).offDiag)).card = 12 * G.card := by
    rw [Finset.card_biUnion hdisj]
    calc ∑ L ∈ G, ((V.filter (fun p => p ∈ L)).offDiag).card
        = ∑ _L ∈ G, 12 := Finset.sum_congr rfl hcard12
      _ = 12 * G.card := by simp [Nat.mul_comm]
  have hoff : V.offDiag.card = V.card * (V.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : V.card with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one]
      rw [Nat.mul_succ, Nat.add_sub_cancel]
  rw [← hbi, ← hoff]
  exact Finset.card_le_card hsub
