import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R2.H2

For any finite sets `V, B ⊆ ℝ²` and family `G` of four-point lines of `V`, each point `b ∈ B`
lies on at most `|V|` lines of `G` (since each such line contains a point of `V` distinct from `b`
that uniquely determines the line together with `b`), giving at most `|B| * |V|` lines meeting `B`.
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

private lemma exists_other_mem_of_four_point_line {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (b : ℝ²) :
    ∃ q ∈ V, q ∈ L ∧ q ≠ b := by
  by_contra h
  push Not at h
  have hsub : (↑L : Set ℝ²) ∩ (V : Set ℝ²) ⊆ {b} := by
    intro x ⟨hxL, hxV⟩
    exact Set.mem_singleton_iff.mpr (h x (Finset.mem_coe.mp hxV) hxL)
  have hle : ((↑L : Set ℝ²) ∩ (V : Set ℝ²)).ncard ≤ ({b} : Set ℝ²).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_singleton b)
  rw [hL.2, Set.ncard_singleton] at hle
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2.H2 := by
  intro V B G hG
  have hsub : G.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆ B.biUnion (fun b => G.filter (fun L => b ∈ L)) := by
    intro L hL
    obtain ⟨hLG, b, hbB, hbL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hLG, hbL⟩⟩
  have hpoint : ∀ b ∈ B, (G.filter (fun L => b ∈ L)).card ≤ V.card := by
    intro b _
    let f : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
      if h : ∃ q ∈ V, q ∈ L ∧ q ≠ b then h.choose else b
    apply Finset.card_le_card_of_injOn f
    · intro L hL
      have hLG : L ∈ G := (Finset.mem_filter.mp hL).1
      have hex := exists_other_mem_of_four_point_line (hG L hLG) b
      simpa [f, hex] using hex.choose_spec.1
    · intro L₁ hL₁ L₂ hL₂ hf
      obtain ⟨hL₁G, hbL₁⟩ := Finset.mem_filter.mp hL₁
      obtain ⟨hL₂G, hbL₂⟩ := Finset.mem_filter.mp hL₂
      have hex1 := exists_other_mem_of_four_point_line (hG L₁ hL₁G) b
      have hex2 := exists_other_mem_of_four_point_line (hG L₂ hL₂G) b
      have hq1 : f L₁ ∈ L₁ ∧ f L₁ ≠ b := by
        simpa [f, hex1] using ⟨hex1.choose_spec.2.1, hex1.choose_spec.2.2⟩
      have hq2 : f L₂ ∈ L₂ ∧ f L₂ ≠ b := by
        simpa [f, hex2] using ⟨hex2.choose_spec.2.1, hex2.choose_spec.2.2⟩
      rcases (hG L₁ hL₁G).1 with ⟨a₁, _, b₁, _, _, hL₁eq⟩
      rcases (hG L₂ hL₂G).1 with ⟨a₂, _, b₂, _, _, hL₂eq⟩
      have hs1 : line[ℝ, b, f L₁] = L₁ :=
        (line_eq_of_mem_pair hq1.2.symm (hL₁eq.symm ▸ hbL₁) (hL₁eq.symm ▸ hq1.1)).trans hL₁eq
      have hs2 : line[ℝ, b, f L₂] = L₂ :=
        (line_eq_of_mem_pair hq2.2.symm (hL₂eq.symm ▸ hbL₂) (hL₂eq.symm ▸ hq2.1)).trans hL₂eq
      rw [← hs1, ← hs2, hf]
  calc (G.filter (fun L => ∃ b ∈ B, b ∈ L)).card
      ≤ (B.biUnion (fun b => G.filter (fun L => b ∈ L))).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, (G.filter (fun L => b ∈ L)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, V.card := Finset.sum_le_sum hpoint
    _ = B.card * V.card := by simp
