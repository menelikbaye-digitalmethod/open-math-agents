import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1

/- References:
None. The proof uses Mathlib and the bound from the task brief.
-/

/-! The factor at 2617 alone exceeds the allowed product. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro r
  refine ⟨0, ?_⟩
  intro n _ _ S _ hsize hcost
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    hcard _ _ h2617
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hden (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have hz' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by
      exact_mod_cast (hsize z hz).2
    linarith only [hz']
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    unfold f
    apply (le_div_iff₀ (hden z hz)).2
    have hnonneg : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
    linarith only [hnonneg]
  have hrest : 1 ≤ ∏ z ∈ S.erase 2617, f z :=
    Finset.one_le_prod fun z hz => hone z (Finset.mem_of_mem_erase hz)
  have hsingle : f 2617 ≤ ∏ z ∈ S, f z := calc
    f 2617 = f 2617 * 1 := (mul_one _).symm
    _ ≤ f 2617 * ∏ z ∈ S.erase 2617, f z :=
      mul_le_mul_of_nonneg_left hrest (zero_le_one.trans (hone 2617 h2617))
    _ = ∏ z ∈ S, f z := Finset.mul_prod_erase S f h2617
  have hcap : f 2617 ≤ 2101 / 2097 := hsingle.trans hcost
  have hcross := (div_le_iff₀ (hden 2617 h2617)).1 hcap
  have hcard' : (3 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
  exfalso
  norm_num at hcross
  linarith only [hcross, hcard']
