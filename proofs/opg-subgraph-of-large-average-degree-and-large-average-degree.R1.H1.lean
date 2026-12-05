import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1
import Mathlib



theorem OMA.solution : OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1.H1 := by
  intro h2 g k hg hk
  obtain ⟨d, hd⟩ := h2 g k hg hk
  refine ⟨d, fun V _ G hG => ?_⟩
  have hnat : d * Fintype.card V ≤ 2 * G.edgeSet.ncard := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · rw [h0, mul_zero]
      exact Nat.zero_le _
    · have hp : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hpos
      rw [le_div_iff₀ hp] at hG
      exact_mod_cast hG
  obtain ⟨H, hne, hk', hgir⟩ := hd V G hnat
  refine ⟨H, hne, ?_, hgir⟩
  have hpos : 0 < H.verts.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
  have hp : (0 : ℝ) < (H.verts.ncard : ℝ) := by exact_mod_cast hpos
  rw [le_div_iff₀ hp]
  exact_mod_cast hk'
