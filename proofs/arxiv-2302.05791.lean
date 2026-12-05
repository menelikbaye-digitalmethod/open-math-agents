import OMAStatements.S_arxiv_2302_05791
import Mathlib

open OMA.S_arxiv_2302_05791

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05791.main := by
  intro m1 m2 m3 m4 m5 hm1 hm2 hm3 hm4 hm5 h135 h24 h25
  have hD : 0 < 1 - m2 - m5 := by linarith
  have hL_eq : ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) = (1 - m2 - m5) / m1 := by
    have hm1' : m1 ≠ 0 := hm1.ne'
    have hm5' : m5 ≠ 0 := hm5.ne'
    field_simp
    linarith
  have huniq : ∀ θ1 θ4 : ℝ, ∃! h : ℝ × ℝ × ℝ,
      LinSys m1 m2 m3 m4 m5 θ1 h.1 h.2.1 θ4 h.2.2 := by
    intro θ1 θ4
    let u : ℝ := m3 * (θ4 - m4 * θ1) / (1 - m2 - m5)
    refine ⟨(θ1 + (m1 / m3) * u, θ4 - u, -(m5 / m3) * u), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · have hm1' : m1 ≠ 0 := hm1.ne'
        have hm3' : m3 ≠ 0 := hm3.ne'
        have hD' : 1 - m2 - m5 ≠ 0 := hD.ne'
        dsimp only [u]; field_simp; ring
      · have hm3' : m3 ≠ 0 := hm3.ne'
        have hm5' : m5 ≠ 0 := hm5.ne'
        have hD' : 1 - m2 - m5 ≠ 0 := hD.ne'
        dsimp only [u]; field_simp; ring
      · have hm2' : m2 ≠ 0 := hm2.ne'
        have hm3' : m3 ≠ 0 := hm3.ne'
        have hm4' : m4 ≠ 0 := hm4.ne'
        have hD' : 1 - m2 - m5 ≠ 0 := hD.ne'
        have hm1_eq : m1 = 1 - m3 - m5 := by linarith
        have hm4_eq : m4 = 1 - m2 := by linarith
        dsimp only [u]; field_simp
        rw [hm1_eq, hm4_eq]; ring
    · rintro ⟨θ2, θ3, θ5⟩ ⟨e1, e2, e3⟩
      have hm1' : m1 ≠ 0 := hm1.ne'
      have hm2' : m2 ≠ 0 := hm2.ne'
      have hm3' : m3 ≠ 0 := hm3.ne'
      have hm4' : m4 ≠ 0 := hm4.ne'
      have hm5' : m5 ≠ 0 := hm5.ne'
      have hD' : 1 - m2 - m5 ≠ 0 := hD.ne'
      have f1 : m1 * (θ4 - θ3) = m3 * (θ2 - θ1) := by
        have := congrArg (· * (m1 * m3)) e1; field_simp at this; linarith
      have f2 : -m3 * θ5 = m5 * (θ4 - θ3) := by
        have := congrArg (· * (m3 * m5)) e2; field_simp at this; linarith
      have f3 : m4 * (θ3 - θ2) = m2 * (θ5 - θ4) := by
        have := congrArg (· * (m2 * m4)) e3; field_simp at this; linarith
      have hu : (1 - m2 - m5) * (θ4 - θ3) = m3 * (θ4 - m4 * θ1) := by
        have hcomb : (m4 * (m1 + m3) - m2 * m5) * (θ4 - θ3) = m3 * ((m2 + m4) * θ4 - m4 * θ1) := by
          linear_combination m4 * f1 + m2 * f2 - m3 * f3
        have hcoeff : m4 * (m1 + m3) - m2 * m5 = 1 - m2 - m5 := by
          linear_combination m4 * h135 + (1 - m5) * h24
        rw [hcoeff, h24, one_mul] at hcomb
        exact hcomb
      have hθ3 : θ3 = θ4 - u := by
        dsimp only [u]
        have : θ4 - θ3 = m3 * (θ4 - m4 * θ1) / (1 - m2 - m5) := eq_div_of_mul_eq hD' (by linarith)
        linarith
      have hθ2 : θ2 = θ1 + (m1 / m3) * u := by
        have h43 : θ4 - θ3 = u := by linarith
        rw [h43] at f1
        have : θ2 - θ1 = m1 * u / m3 := eq_div_of_mul_eq hm3' (by linarith)
        linarith [show m1 * u / m3 = (m1 / m3) * u by ring]
      have hθ5 : θ5 = -(m5 / m3) * u := by
        have h43 : θ4 - θ3 = u := by linarith
        rw [h43] at f2
        have : θ5 = -(m5 * u) / m3 := eq_div_of_mul_eq hm3' (by linarith)
        linarith [show -(m5 * u) / m3 = -(m5 / m3) * u by ring]
      exact Prod.ext hθ2 (Prod.ext hθ3 hθ5)
  refine ⟨huniq, ?_, ?_, ?_⟩
  · let L : ℝ := m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5))
    have hLm4 : L < m4 := by
      dsimp only [L]; rw [hL_eq]
      have : 0 < (1 - m2 - m5) / m1 := div_pos hD hm1
      linarith
    let r : ℝ := (max 0 L + m4) / 2
    have hr_pos : 0 < r := by
      have : 0 ≤ max 0 L := le_max_left _ _
      dsimp only [r]; linarith
    have hLr : L < r := by
      have : L ≤ max 0 L := le_max_right _ _
      dsimp only [r]; linarith
    have hrm4 : r < m4 := by
      have : max 0 L < m4 := max_lt hm4 hLm4
      dsimp only [r]; linarith
    refine ⟨(-1, -r), ?_⟩
    show -1 < (0 : ℝ) ∧ -r < 0 ∧ L < -r / -1 ∧ -r / -1 < m4
    rw [neg_div_neg_eq, div_one]
    exact ⟨by norm_num, by linarith, hLr, hrm4⟩
  · let L : ℝ := m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5))
    have heq : ThetaL m1 m4 m5 =
        ({p : ℝ × ℝ | p.1 < 0} ∩ {p | p.2 < 0}) ∩
        ({p | p.2 < L * p.1} ∩ {p | m4 * p.1 < p.2}) := by
      ext ⟨x, y⟩
      simp only [ThetaL, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hx, hy, h1, h2⟩
        exact ⟨⟨hx, hy⟩, ⟨(lt_div_iff_of_neg hx).mp h1, (div_lt_iff_of_neg hx).mp h2⟩⟩
      · rintro ⟨⟨hx, hy⟩, ⟨h1, h2⟩⟩
        exact ⟨hx, hy, (lt_div_iff_of_neg hx).mpr h1, (div_lt_iff_of_neg hx).mpr h2⟩
    rw [heq]
    exact ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).inter
      ((isOpen_lt continuous_snd (continuous_const.mul continuous_fst)).inter
      (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd))
  · intro θ1 θ4 θ2 θ3 θ5 hmem hsys
    rcases hmem with ⟨hθ1, hθ4, hlow, hhigh⟩
    let u : ℝ := m3 * (θ4 - m4 * θ1) / (1 - m2 - m5)
    have hsol : (θ2, θ3, θ5) = (θ1 + (m1 / m3) * u, θ4 - u, -(m5 / m3) * u) := by
      obtain ⟨h0, _, h0u⟩ := huniq θ1 θ4
      have h1 := h0u (θ2, θ3, θ5) hsys
      have h2 := h0u (θ1 + (m1 / m3) * u, θ4 - u, -(m5 / m3) * u) (by
        refine ⟨?_, ?_, ?_⟩
        · have hm1' : m1 ≠ 0 := hm1.ne'; have hm3' : m3 ≠ 0 := hm3.ne'
          have hD' : 1 - m2 - m5 ≠ 0 := hD.ne'; dsimp only [u]; field_simp; ring
        · have hm3' : m3 ≠ 0 := hm3.ne'; have hm5' : m5 ≠ 0 := hm5.ne'
          have hD' : 1 - m2 - m5 ≠ 0 := hD.ne'; dsimp only [u]; field_simp; ring
        · have hm2' : m2 ≠ 0 := hm2.ne'; have hm3' : m3 ≠ 0 := hm3.ne'
          have hm4' : m4 ≠ 0 := hm4.ne'; have hD' : 1 - m2 - m5 ≠ 0 := hD.ne'
          have hm1_eq : m1 = 1 - m3 - m5 := by linarith
          have hm4_eq : m4 = 1 - m2 := by linarith
          dsimp only [u]; field_simp
          rw [hm1_eq, hm4_eq]; ring)
      exact h1.trans h2.symm
    have hθ2_eq : θ2 = θ1 + (m1 / m3) * u := congrArg Prod.fst hsol
    have hθ3_eq : θ3 = θ4 - u := congrArg (fun p => p.2.1) hsol
    have hθ5_eq : θ5 = -(m5 / m3) * u := congrArg (fun p => p.2.2) hsol
    have hm4_lt : m4 * θ1 < θ4 := (div_lt_iff_of_neg hθ1).mp hhigh
    have hu_pos : 0 < u := div_pos (mul_pos hm3 (by linarith)) hD
    have hlow' : θ4 < (m4 - (1 - m2 - m5) / m1) * θ1 := by
      rw [hL_eq] at hlow
      exact (lt_div_iff_of_neg hθ1).mp hlow
    have hθ2_neg : θ2 < 0 := by
      rw [hθ2_eq]
      have hrewrite : θ1 + (m1 / m3) * u =
          m1 * (θ4 - (m4 - (1 - m2 - m5) / m1) * θ1) / (1 - m2 - m5) := by
        have hm1' : m1 ≠ 0 := hm1.ne'; have hm3' : m3 ≠ 0 := hm3.ne'
        have hD' : 1 - m2 - m5 ≠ 0 := hD.ne'
        dsimp only [u]; field_simp; ring
      rw [hrewrite]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm1 (by linarith)) hD
    have hθ3_neg : θ3 < 0 := by rw [hθ3_eq]; linarith
    have hθ5_neg : θ5 < 0 := by
      rw [hθ5_eq]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hm5 hm3)) hu_pos
    exact ⟨hθ2_neg, hθ3_neg, hθ5_neg⟩
