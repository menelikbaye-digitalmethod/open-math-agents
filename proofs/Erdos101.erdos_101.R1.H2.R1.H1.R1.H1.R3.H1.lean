import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3
-- Credit: @dogaozden

open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3.H1 := by
  intro δ hδ S T hS hinj hT
  have hsum : ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) = T.card := by
    have h : T.card = ∑ y : S, (T.filter (fun e => e.2.1 = y)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_univ e.2.1)
    exact_mod_cast h.symm
  have hex : ∃ y : S, δ * S.card ≤ ((T.filter (fun e => e.2.1 = y)).card : ℝ) := by
    by_contra h
    push_neg at h
    have hne : (Finset.univ : Finset S).Nonempty := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun y _ => h y)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hlt
    have he : (S.card : ℝ) * (δ * S.card) = δ * (S.card : ℝ) ^ 2 := by ring
    linarith
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, hy, ?_⟩
  apply Finset.card_image_of_injOn
  intro e he f hf hef
  obtain ⟨heT, hey⟩ := Finset.mem_filter.mp he
  obtain ⟨hfT, hfy⟩ := Finset.mem_filter.mp hf
  apply hinj heT hfT
  change e.1 = f.1 at hef
  dsimp only
  rw [hef, hey, hfy]
