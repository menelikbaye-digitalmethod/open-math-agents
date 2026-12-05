import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R3

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3.R3.H2

Any family `G` of four-point lines each meeting disjoint sets `X` and `Y` injects into the
bipartite edge set `((X ×ˢ Y).filter (fun z => line[ℝ, z.1, z.2] ∈ G))`, since two distinct points
on a four-point line uniquely recover the line.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private lemma line_eq_of_mem_pair {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  apply le_antisymm (affineSpan_pair_le_of_mem_of_mem hp hq)
  intro r hr
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp hq hr ⊢
  obtain ⟨tp, htp⟩ := hp
  obtain ⟨tq, htq⟩ := hq
  obtain ⟨tr, htr⟩ := hr
  have hne : tq - tp ≠ 0 := fun h0 => hpq (by rw [← htp, ← htq, show tp = tq by linarith])
  refine ⟨(tr - tp) / (tq - tp), ?_⟩
  ext i
  have hp_i : p i = (1 - tp) * a i + tp * b i := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun v : ℝ² => v i) htp.symm
  have hq_i : q i = (1 - tq) * a i + tq * b i := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun v : ℝ² => v i) htq.symm
  have hr_i : r i = (1 - tr) * a i + tr * b i := by
    simpa [AffineMap.lineMap_apply_module] using congrArg (fun v : ℝ² => v i) htr.symm
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hp_i, hq_i, hr_i]
  field_simp [hne]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R3.H2 := by
  intro V X Y G hdisj hG
  let px : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ x ∈ X, x ∈ L then h.choose else 0
  let py : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ y ∈ Y, y ∈ L then h.choose else 0
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L => (px L, py L)
  have hrec : ∀ L ∈ G, px L ∈ X ∧ py L ∈ Y ∧ line[ℝ, px L, py L] = L := by
    intro L hL
    obtain ⟨hL4, hx, hy⟩ := hG L hL
    have hx_spec : px L ∈ X ∧ px L ∈ L := by simpa [px, hx] using hx.choose_spec
    have hy_spec : py L ∈ Y ∧ py L ∈ L := by simpa [py, hy] using hy.choose_spec
    rcases hL4.1 with ⟨a, _, b, _, _, hLeq⟩
    exact ⟨hx_spec.1, hy_spec.1, (line_eq_of_mem_pair (fun (heq : px L = py L) => Finset.disjoint_left.mp hdisj hx_spec.1 (heq ▸ hy_spec.1))
      (hLeq.symm ▸ hx_spec.2 : px L ∈ line[ℝ, a, b]) (hLeq.symm ▸ hy_spec.2 : py L ∈ line[ℝ, a, b])).trans hLeq⟩
  apply Finset.card_le_card_of_injOn f
  · intro L hL
    obtain ⟨hxX, hyY, hline⟩ := hrec L hL
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, by simpa [f, hline] using hL⟩
  · intro L₁ hL₁ L₂ hL₂ hf
    rw [← (hrec L₁ hL₁).2.2, ← (hrec L₂ hL₂).2.2, show px L₁ = px L₂ from congrArg Prod.fst hf,
      show py L₁ = py L₂ from congrArg Prod.snd hf]
