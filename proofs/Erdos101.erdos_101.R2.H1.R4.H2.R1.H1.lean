import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1
import Mathlib

-- READY step Erdos101.erdos_101.R2.H1.R4.H2.R1.H1 | PR 47699 | by S6 (claude-code, claude-sonnet-5-5)

namespace S6Prune

open Finset

/-- Greedy minimum-degree peeling with three projections: repeatedly delete a whole
fibre of size below `c`. Each deletion removes fewer than `c` elements and shrinks one
projected image by one point. -/
theorem prune {α β : Type*} [DecidableEq α] [DecidableEq β]
    (p : Fin 3 → α → β) (c : ℝ) (hc : 0 ≤ c) :
    ∀ T : Finset α, ∃ T' ⊆ T,
      (∀ e ∈ T', ∀ i, c ≤ ((T'.filter (fun f => p i f = p i e)).card : ℝ)) ∧
      (T.card : ℝ) ≤ T'.card +
        c * ∑ j, (((T.image (p j)).card : ℝ) - (T'.image (p j)).card) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    by_cases hgood : ∀ e ∈ T, ∀ i, c ≤ ((T.filter (fun f => p i f = p i e)).card : ℝ)
    · exact ⟨T, subset_refl _, hgood, by simp⟩
    · push_neg at hgood
      obtain ⟨e, he, i, hlt⟩ := hgood
      set T₀ := T.filter (fun f => ¬ p i f = p i e) with hT₀
      have hsub : T₀ ⊂ T := by
        refine ⟨filter_subset _ _, fun h => ?_⟩
        have := h he
        simp [hT₀] at this
      obtain ⟨T', hT'sub, hT'good, hT'bound⟩ := ih T₀ hsub
      refine ⟨T', hT'sub.trans hsub.1, hT'good, ?_⟩
      have hsplit : (T.card : ℝ) =
          (T.filter (fun f => p i f = p i e)).card + T₀.card := by
        have := Finset.card_filter_add_card_filter_not (s := T) (fun f => p i f = p i e)
        rw [hT₀]
        exact_mod_cast this.symm
      have himg : ∀ j, ((T₀.image (p j)).card : ℝ) ≤ (T.image (p j)).card := fun j => by
        exact_mod_cast card_le_card (image_subset_image hsub.1)
      have himg_i : ((T₀.image (p i)).card : ℝ) + 1 ≤ (T.image (p i)).card := by
        have hs : T₀.image (p i) ⊆ (T.image (p i)).erase (p i e) := by
          intro y hy
          simp only [mem_image, hT₀, mem_filter] at hy
          obtain ⟨f, ⟨hfT, hfne⟩, rfl⟩ := hy
          exact mem_erase.2 ⟨hfne, mem_image_of_mem _ hfT⟩
        have h2 := card_le_card hs
        rw [card_erase_of_mem (mem_image_of_mem _ he)] at h2
        have h3 : 0 < (T.image (p i)).card := card_pos.2 ⟨_, mem_image_of_mem _ he⟩
        have h4 : (T₀.image (p i)).card + 1 ≤ (T.image (p i)).card := by omega
        exact_mod_cast h4
      have hdiff : ∑ j, (((T.image (p j)).card : ℝ) - (T'.image (p j)).card) =
          ∑ j, (((T₀.image (p j)).card : ℝ) - (T'.image (p j)).card) +
          ∑ j, (((T.image (p j)).card : ℝ) - (T₀.image (p j)).card) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        ring
      have h1 : (1 : ℝ) ≤ ∑ j, (((T.image (p j)).card : ℝ) - (T₀.image (p j)).card) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i)]
        have : 0 ≤ ∑ j ∈ univ.erase i, (((T.image (p j)).card : ℝ) - (T₀.image (p j)).card) :=
          sum_nonneg (fun j _ => by linarith [himg j])
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hc
      rw [hdiff, mul_add]
      linarith

end S6Prune

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1.H1 := by
  classical
  intro ρ hρ
  refine ⟨ρ / 2, ρ / 6, by positivity, by positivity, 0, ?_⟩
  intro V _ _ V0 V1 V2 _ _ _ _ _ _ T hT _ _
  set n : ℝ := (V.card : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  let p : Fin 3 → (V × V × V) → V := ![fun e => e.1, fun e => e.2.1, fun e => e.2.2]
  obtain ⟨T', hsub, hgood, hbound⟩ :=
    S6Prune.prune p (ρ / 6 * n) (by positivity) T
  refine ⟨T', hsub, ?_, ?_⟩
  · have himg : ∀ j, ((T.image (p j)).card : ℝ) - (T'.image (p j)).card ≤ n := by
      intro j
      have h1 : (T.image (p j)).card ≤ V.card := by
        have := Finset.card_le_univ (T.image (p j))
        simpa [Fintype.card_coe] using this
      have h1' : ((T.image (p j)).card : ℝ) ≤ n := by rw [hn]; exact_mod_cast h1
      have h2 : (0 : ℝ) ≤ (T'.image (p j)).card := by positivity
      linarith
    have hsum : ∑ j, (((T.image (p j)).card : ℝ) - (T'.image (p j)).card) ≤ 3 * n := by
      calc ∑ j, (((T.image (p j)).card : ℝ) - (T'.image (p j)).card)
          ≤ ∑ _j : Fin 3, n := Finset.sum_le_sum (fun j _ => himg j)
        _ = 3 * n := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ρ / 6 * n)
    nlinarith
  · intro e he
    have h := hgood e he
    refine ⟨?_, ?_, ?_⟩
    · convert h 0 using 4
      exact Iff.rfl
    · convert h 1 using 4
      exact Iff.rfl
    · convert h 2 using 4
      exact Iff.rfl
