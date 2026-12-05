import OMAStatements.S_arxiv_2404_00479
import Mathlib

-- Lemma 4.1 of arXiv:2404.00479. For b ≤ a, Bernoulli's inequality gives
-- (a - b)^(p-1) ≥ a^(p-1) - (p-1) a^(p-2) b. For a < b, superadditivity of x ↦ x^(p-1) gives
-- a^(p-1) + (b - a)^(p-1) ≤ b^(p-1) ≤ (p-1) b^(p-1).

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_00479.main := by
  intro p a b hp ha hb
  have hmax : 0 ≤ max (a ^ (p - 2)) (b ^ (p - 2)) :=
    le_max_of_le_left (Real.rpow_nonneg ha _)
  rcases le_or_gt b a with hba | hab
  · -- case b ≤ a
    have hd : 0 ≤ a - b := sub_nonneg.mpr hba
    have h1 : |a - b| ^ (p - 2) * (a - b) = (a - b) ^ (p - 1) := by
      rw [abs_of_nonneg hd]
      rcases hd.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
      · rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [h1]
    rcases ha.eq_or_lt with h0 | hapos
    · have hb0 : b = 0 := le_antisymm (h0 ▸ hba) hb
      subst hb0
      simp
    · have hB := one_add_mul_self_le_rpow_one_add (s := -(b / a)) (p := p - 1)
        (by
          have : b / a ≤ 1 := (div_le_one hapos).mpr hba
          linarith) (by linarith)
      have hfac : a - b = a * (1 + -(b / a)) := by field_simp; ring
      have hpow : (a - b) ^ (p - 1) = a ^ (p - 1) * (1 + -(b / a)) ^ (p - 1) := by
        rw [hfac, Real.mul_rpow hapos.le (by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr ((div_le_one hapos).mpr hba))]
      have hsplit : a ^ (p - 1) = a ^ (p - 2) * a := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hapos, Real.rpow_one]
      have hapow : 0 ≤ a ^ (p - 1) := Real.rpow_nonneg ha _
      have h2 : a ^ (p - 1) * (1 + (p - 1) * -(b / a)) ≤ (a - b) ^ (p - 1) := by
        rw [hpow]; exact mul_le_mul_of_nonneg_left hB hapow
      have h3 : a ^ (p - 1) * (1 + (p - 1) * -(b / a)) = a ^ (p - 1) - (p - 1) * a ^ (p - 2) * b := by
        rw [hsplit]; field_simp; ring
      have h4 : (p - 1) * a ^ (p - 2) * b ≤ (p - 1) * max (a ^ (p - 2)) (b ^ (p - 2)) * b :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) hb
      linarith
  · -- case a < b
    have hbpos : 0 < b := lt_of_le_of_lt ha hab
    have hd : 0 < b - a := sub_pos.mpr hab
    have h1 : |a - b| ^ (p - 2) * (a - b) = -(b - a) ^ (p - 1) := by
      rw [abs_of_neg (by linarith), neg_sub,
        show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hd, Real.rpow_one]
      ring
    rw [h1]
    have h2 := Real.add_rpow_le_rpow_add ha hd.le (p := p - 1) (by linarith)
    rw [add_sub_cancel] at h2
    have hbp : 0 ≤ b ^ (p - 1) := Real.rpow_nonneg hb _
    have hsplit : b ^ (p - 1) = b ^ (p - 2) * b := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hbpos, Real.rpow_one]
    have h4 : (p - 1) * (b ^ (p - 2) * b) ≤ (p - 1) * max (a ^ (p - 2)) (b ^ (p - 2)) * b := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)) hb
    nlinarith [hsplit ▸ hbp]
