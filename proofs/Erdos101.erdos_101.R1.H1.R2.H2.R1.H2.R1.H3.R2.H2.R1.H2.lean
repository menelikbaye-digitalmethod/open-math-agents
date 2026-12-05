import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R1

/-!
# Proof of Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R1.H3.R2.H2.R1.H2

Rainbow secant projection onto disjoint parts `X ×ˢ Y`: each line meeting both `X` and `Y`
maps injectively to a pair `(x, y) ∈ X ×ˢ Y` spanning it.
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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R1.H2 := by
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
    have hne : px L ≠ py L := by
      intro heq
      exact Finset.disjoint_left.mp hdisj hx_spec.1 (heq ▸ hy_spec.1)
    rcases hL4.1 with ⟨a, _, b, _, _, hLeq⟩
    have hline : line[ℝ, px L, py L] = L := by
      have hpx : px L ∈ line[ℝ, a, b] := hLeq.symm ▸ hx_spec.2
      have hpy : py L ∈ line[ℝ, a, b] := hLeq.symm ▸ hy_spec.2
      exact (line_eq_of_mem_pair hne hpx hpy).trans hLeq
    exact ⟨hx_spec.1, hy_spec.1, hline⟩
  apply Finset.card_le_card_of_injOn f
  · intro L hL
    obtain ⟨hxX, hyY, hline⟩ := hrec L hL
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, by simpa [f, hline] using hL⟩
  · intro L₁ hL₁ L₂ hL₂ hf
    have h1 := (hrec L₁ hL₁).2.2
    have h2 := (hrec L₂ hL₂).2.2
    have hx : px L₁ = px L₂ := congrArg Prod.fst hf
    have hy : py L₁ = py L₂ := congrArg Prod.snd hf
    rw [← h1, ← h2, hx, hy]
