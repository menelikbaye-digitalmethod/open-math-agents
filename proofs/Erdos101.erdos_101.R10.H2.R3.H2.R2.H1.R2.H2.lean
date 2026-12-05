import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H2 := by
  intro U C hU hC inc n hn m hm u hu v hv huv hnu0 hnv0 hmu0 hmv0
  have hnu : n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 := hnu0
  have hnv : n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0 := hnv0
  have hmu : m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0 := hmu0
  have hmv : m 0 * v 0 + m 1 * v 1 + m 2 * (1 - v 2) = 0 := hmv0
  obtain ⟨hu1, hu2⟩ := hU u hu
  obtain ⟨hv1, hv2⟩ := hU v hv
  obtain ⟨hn1, hn2⟩ := hC n hn
  obtain ⟨hm1, hm2⟩ := hC m hm
  have hw : 0 < 1 - u 2 := by linarith
  have hw' : 0 < 1 - v 2 := by linarith
  have hA : n 0 * (u 0 * (1 - v 2) - v 0 * (1 - u 2))
      + n 1 * (u 1 * (1 - v 2) - v 1 * (1 - u 2)) = 0 := by
    linear_combination (1 - v 2) * hnu - (1 - u 2) * hnv
  have hB : m 0 * (u 0 * (1 - v 2) - v 0 * (1 - u 2))
      + m 1 * (u 1 * (1 - v 2) - v 1 * (1 - u 2)) = 0 := by
    linear_combination (1 - v 2) * hmu - (1 - u 2) * hmv
  have hcross : n 0 * m 1 - n 1 * m 0 = 0 := by
    by_contra hne
    have ha : (u 0 * (1 - v 2) - v 0 * (1 - u 2)) * (n 0 * m 1 - n 1 * m 0) = 0 := by
      linear_combination m 1 * hA - n 1 * hB
    have hb : (u 1 * (1 - v 2) - v 1 * (1 - u 2)) * (n 0 * m 1 - n 1 * m 0) = 0 := by
      linear_combination n 0 * hB - m 0 * hA
    have halpha : u 0 * (1 - v 2) - v 0 * (1 - u 2) = 0 :=
      (mul_eq_zero.mp ha).resolve_right hne
    have hbeta : u 1 * (1 - v 2) - v 1 * (1 - u 2) = 0 :=
      (mul_eq_zero.mp hb).resolve_right hne
    have hkey : ((1 - u 2) * (1 - v 2)) * (2 * ((1 - v 2) - (1 - u 2))) = 0 := by
      linear_combination (-(1 - v 2) ^ 2) * hu1 + (1 - u 2) ^ 2 * hv1
        + (u 0 * (1 - v 2) + v 0 * (1 - u 2)) * halpha
        + (u 1 * (1 - v 2) + v 1 * (1 - u 2)) * hbeta
    have hpos : (1 - u 2) * (1 - v 2) ≠ 0 := (mul_pos hw hw').ne'
    have h2' : 2 * ((1 - v 2) - (1 - u 2)) = 0 := (mul_eq_zero.mp hkey).resolve_left hpos
    have h2 : u 2 = v 2 := by linarith
    have e0 : (u 0 - v 0) * (1 - v 2) = 0 := by
      linear_combination halpha - v 0 * h2
    have e1 : (u 1 - v 1) * (1 - v 2) = 0 := by
      linear_combination hbeta - v 1 * h2
    have h0 : u 0 = v 0 := sub_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right hw'.ne')
    have h1 : u 1 = v 1 := sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hw'.ne')
    apply huv
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hdot : (n 0 * m 0 + n 1 * m 1) ^ 2 = 1 := by
    linear_combination (m 0 ^ 2 + m 1 ^ 2) * hn1 + hm1
      - (n 0 * m 1 - n 1 * m 0) * hcross
  have hfac : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) = 0 := by
    linear_combination hdot
  have e01 : n 0 = m 0 ∧ n 1 = m 1 := by
    rcases mul_eq_zero.mp hfac with hd | hd
    · have hs : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by
        linear_combination hn1 + hm1 - 2 * hd
      have s0 := sq_nonneg (n 0 - m 0)
      have s1 := sq_nonneg (n 1 - m 1)
      have t0 : (n 0 - m 0) ^ 2 = 0 := by linarith
      have t1 : (n 1 - m 1) ^ 2 = 0 := by linarith
      have r0 : n 0 - m 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp t0
      have r1 : n 1 - m 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp t1
      exact ⟨by linarith, by linarith⟩
    · have hs : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by
        linear_combination hn1 + hm1 + 2 * hd
      have s0 := sq_nonneg (n 0 + m 0)
      have s1 := sq_nonneg (n 1 + m 1)
      have t0 : (n 0 + m 0) ^ 2 = 0 := by linarith
      have t1 : (n 1 + m 1) ^ 2 = 0 := by linarith
      have r0 : n 0 + m 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp t0
      have r1 : n 1 + m 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp t1
      exfalso
      rcases hn2 with g | ⟨g, g'⟩ <;> rcases hm2 with k | ⟨k, k'⟩ <;> linarith
  obtain ⟨f0, f1⟩ := e01
  have e2 : (n 2 - m 2) * (1 - u 2) = 0 := by
    linear_combination hnu - hmu - u 0 * f0 - u 1 * f1
  have f2 : n 2 = m 2 := sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right hw.ne')
  funext i
  fin_cases i
  · exact f0
  · exact f1
  · exact f2
