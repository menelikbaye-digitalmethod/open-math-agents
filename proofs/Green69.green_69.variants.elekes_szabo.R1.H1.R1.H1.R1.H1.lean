import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1

-- Credit: @DTitovAI

/-!
An integer greater than the reciprocal density gives the required
natural-number threshold. Taking the maximum of the degree and one
handles the lower bound on the degree without changing the point set.
-/

open Green69

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1.H1 := by
  intro h d c hc
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 : ℝ) / c)
  have hkpos : 0 < (k : ℝ) := (div_pos one_pos hc).trans hk
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hkpos)
  have hkc : 1 ≤ (k : ℝ) * c := ((div_lt_iff₀ hc).mp hk).le
  obtain ⟨n₀, hn₀⟩ := h (max 1 d) k (le_max_left 1 d) hk1
  refine ⟨n₀, fun B hB hline hcurve hdensity => hn₀ B hB hline ?_ ?_⟩
  · obtain ⟨G, hirr, hdeg, hvanish⟩ := hcurve
    exact ⟨G, hirr, hdeg.trans (le_max_right 1 d), hvanish⟩
  · have hreal : (B.card : ℝ) ^ 2 ≤ (k : ℝ) * ((tripleLines B).ncard : ℝ) := by
      calc
        (B.card : ℝ) ^ 2 = 1 * (B.card : ℝ) ^ 2 := by simp
        _ ≤ ((k : ℝ) * c) * (B.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hkc (sq_nonneg _)
        _ = (k : ℝ) * (c * (B.card : ℝ) ^ 2) := by ring
        _ ≤ (k : ℝ) * ((tripleLines B).ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hdensity hkpos.le
    exact_mod_cast hreal
