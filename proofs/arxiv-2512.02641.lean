import OMAStatements.S_arxiv_2512_02641
import Mathlib

open OMA.S_arxiv_2512_02641 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02641.main := by
  intro s t₁ t₂ hs1 hs2 ht1 ht2
  have hs0 : 0 < s := by linarith
  have hD : 0 < s * t₁ + (1 - s) * t₂ := by nlinarith
  set D := s * t₁ + (1 - s) * t₂ with hDdef
  constructor
  · rcases le_total (s / t₂) (s ^ 2 / D) with h | h
    · rw [min_eq_left h]
      refine ⟨0, 1 / t₂, le_refl _, by positivity, by simp [ht2.ne'], ?_⟩
      rw [max_eq_right]
      · field_simp; ring
      · have : 0 ≤ s * (1 / t₂) := by positivity
        nlinarith
    · rw [min_eq_right h]
      refine ⟨s / D, (1 - s) / D, by positivity, div_nonneg (by linarith) hD.le, ?_, ?_⟩
      · field_simp; rw [hDdef]; ring
      · have e : s * ((1 - s) / D) + (2 * s - 1) * (s / D) = s * (s / D) := by
          field_simp; ring
        rw [e, max_self]; ring
  · rintro a ⟨b₁, b₂, h1, h2, h3, rfl⟩
    have hA : s / t₂ * t₂ = s := by field_simp
    have hB : s ^ 2 / D * D = s ^ 2 := by field_simp
    set A := s / t₂
    set B := s ^ 2 / D
    rcases le_or_gt (s * b₂) ((1 - s) * b₁) with hc | hc
    · refine le_trans (min_le_right _ _) (le_trans ?_ (le_max_left _ _))
      -- B ≤ s b1 ; b1 D ≥ s
      have hbD : s ≤ b₁ * D := by
        rw [hDdef]; nlinarith [mul_le_mul_of_nonneg_left hc ht2.le]
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon hD]
    · refine le_trans ?_ (le_max_right _ _)
      have hm1 : min A B ≤ A := min_le_left _ _
      have hm2 : min A B ≤ B := min_le_right _ _
      set m := min A B
      have hbD : b₁ * D < s := by
        rw [hDdef]; nlinarith [mul_lt_mul_of_pos_left hc ht2]
      -- s * f2 = (s - b1 D) A + b1 D B
      have key : s * (s * b₂ + (2 * s - 1) * b₁) = (s - b₁ * D) * A + (b₁ * D) * B := by
        have e1 : b₂ = (1 - t₁ * b₁) / t₂ := by field_simp; linarith
        have eA : A = s / t₂ := rfl
        have eB : B = s ^ 2 / D := rfl
        have hDne := hD.ne'; rw [e1, eA, eB]; field_simp; rw [hDdef]; ring
      have : s * m ≤ s * (s * b₂ + (2 * s - 1) * b₁) := by
        rw [key]; nlinarith [mul_nonneg (sub_nonneg.mpr hbD.le) (sub_nonneg.mpr hm1),
          mul_nonneg (mul_nonneg h1 hD.le) (sub_nonneg.mpr hm2)]
      exact le_of_mul_le_mul_left this hs0
