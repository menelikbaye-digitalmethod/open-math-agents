import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3
import Mathlib

/-
Behrend's lower bound for three-term-progression-free sets. The analytic content is
Mathlib's `Behrend.roth_lower_bound` (constant 4, every N); what is added here is only
the bridge from Mathlib's `rothNumberNat` (subsets of `range N`) to the extremal number
`r 3 N` of this project (subsets of `Icc 1 N`), by shifting a set by one. It uses the
lemmas `free_of_noAP` and `card_le_maxCard` of the reductions R2.H1.R1 and R2 on main.
-/

namespace E142W

open Erdos142 Filter Real

lemma roth_le_r_three (L : ℕ) : rothNumberNat L ≤ r 3 L := by
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec L
  have hS : t.image (· + 1) ⊆ Finset.Icc 1 L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (ht hy)
    simp only [Finset.mem_Icc]; omega
  have hSc : (t.image (· + 1)).card = t.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have hfS : ((t.image (· + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
    rintro ⟨a, d, hd, hmem⟩
    have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    simp only [Finset.mem_image] at h0 h1 h2
    obtain ⟨x0, hx0, e0⟩ := h0
    obtain ⟨x1, hx1, e1⟩ := h1
    obtain ⟨x2, hx2, e2⟩ := h2
    have := threeAPFree_iff_eq_right.mp hfree (Finset.mem_coe.mpr hx0)
      (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2) (by omega)
    omega
  have := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hS hfS
  rw [← hcard, ← hSc]; exact this

end E142W

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  have hB := Behrend.roth_lower_bound (N := N)
  have hle : (rothNumberNat N : ℝ) ≤ (Erdos142.r 3 N : ℝ) := by
    exact_mod_cast E142W.roth_le_r_three N
  exact hB.trans hle
