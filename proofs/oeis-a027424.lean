import OMAStatements.S_oeis_a027424
import Mathlib

open Finset OMA.S_oeis_a027424

theorem OMA.solution : type_of% @OMA.S_oeis_a027424.main := by
  intro n hn
  rw [sum_congr rfl (g := fun m => if m ∈ prods n then 1 else 0), sum_boole, filter_mem_eq_inter, inter_eq_right.mpr]
  · rfl
  · intro m hm
    simp only [prods, mem_image, mem_product, mem_Icc] at hm ⊢
    obtain ⟨⟨i, j⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ := hm
    constructor <;> nlinarith
  intro m hm
  simp only [mem_Icc] at hm
  split_ifs with h
  · simp only [prods, mem_image, mem_product, mem_Icc] at h
    obtain ⟨⟨i, j⟩, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩ := h
    refine Int.sign_eq_one_of_pos (lt_of_lt_of_le ?_ (single_le_sum (fun k _ => ?_) (mem_Icc.2 ⟨h1, show i ≤ n ^ 2 by nlinarith⟩)))
    · simp [show i * j ≤ n * i by nlinarith]
      omega
    · dsimp only
      split_ifs <;> norm_num
  · rw [OMA.S_oeis_a027424.inner, sum_eq_zero]
    · rfl
    intro k hk
    split_ifs with c1 c2 c3 <;> try simp
    obtain ⟨j, rfl⟩ := c1
    refine h (mem_image.2 ⟨⟨k, j⟩, ?_, rfl⟩)
    simp only [mem_product, mem_Icc] at hk ⊢
    refine ⟨⟨hk.1, c3⟩, ?_, ?_⟩ <;> nlinarith
