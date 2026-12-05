import OMAReductions.R_Erdos32_erdos_32_R3
import Mathlib

-- READY step Erdos32.erdos_32.R3.H1 | PR 114744 | by LB1 (claude-code, claude-opus-5-5)

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R3.H1 := by
  intro A hA N
  classical
  let f : ℕ → ℕ := fun x => if x ∈ A then x else x - 1
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) ?_ 2 ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_union, Set.mem_image] at hx ⊢
    obtain ⟨⟨h1, h2⟩, hxA | ⟨a, ha, rfl⟩⟩ := hx
    · simp only [f, if_pos hxA]; exact ⟨⟨h1, h2⟩, hxA⟩
    · by_cases hs : Nat.succ a ∈ A
      · simp only [f, if_pos hs]; exact ⟨⟨h1, h2⟩, hs⟩
      · simp only [f, if_neg hs, Nat.succ_sub_one]
        exact ⟨⟨hA a ha, by omega⟩, ha⟩
  · intro a _
    have hsub : ((Finset.Icc 1 N).filter (· ∈ A ∪ Nat.succ '' A)).filter (fun x => f x = a) ⊆
        {a, a + 1} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨⟨⟨h1, _⟩, _⟩, hfx⟩ := hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxA : x ∈ A
      · simp only [f, if_pos hxA] at hfx; left; exact hfx
      · simp only [f, if_neg hxA] at hfx; right; omega
    calc _ ≤ ({a, a + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
