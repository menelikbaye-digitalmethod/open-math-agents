import OMAReductions.R_oeis_a363381_R1
import Mathlib

-- Step oeis-a363381.R1.H1: hypothesis H1 of reduction oeis-a363381.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a363381 OMA.R_oeis_a363381_R1

theorem OMA.solution : OMA.R_oeis_a363381_R1.H1 := by
  intro n
  refine ⟨?_, ?_, fun _ => ⟨false, false, false⟩, fun j => (0, (j.val : ℤ)), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun i j h => by simpa using h)]
    simp
  · intro c hc
    simp only [Finset.mem_image, Finset.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    simp only [board, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(i, 0), ⟨hi, by omega⟩, rfl⟩
  · intro j c hc
    simp only [copy, Motion.move, Finset.mem_image, Finset.mem_range] at hc
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hc
    simp only [board, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(i, j.val), ⟨hi, j.isLt⟩, by simp⟩
  · intro j j' hne
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    simp only [Finset.mem_inter, copy, Motion.move, Finset.mem_image, Finset.mem_range] at hc
    obtain ⟨⟨_, ⟨i, hi, rfl⟩, rfl⟩, ⟨_, ⟨i', hi', rfl⟩, h⟩⟩ := hc
    apply hne
    ext
    simp at h
    omega
  · intro x hx
    simp only [board, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product,
      Finset.mem_range] at hx
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hx
    refine ⟨⟨b, hb⟩, ?_⟩
    simp only [copy, Motion.move, Finset.mem_image, Finset.mem_range]
    exact ⟨_, ⟨a, ha, rfl⟩, by simp⟩
