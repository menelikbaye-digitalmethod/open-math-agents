import OMAStatements.S_mse_4191843
import Mathlib

open OMA.S_mse_4191843

lemma S2_4191843_rot (p q : Point) : sqDist (rotate p) (rotate q) = sqDist p q := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [sqDist, rotate]
  linear_combination (((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / 4) * hs

lemma S2_4191843_refl (p q : Point) : sqDist (reflect p) (reflect q) = sqDist p q := by
  simp only [sqDist, reflect]; ring

lemma S2_4191843_rot0 : rotate (0, 0) = (0, 0) := by simp [rotate]

lemma S2_4191843_refl0 : reflect (0, 0) = (0, 0) := by simp [reflect]

lemma S2_4191843_sym (f : Point → Point) (hf : f ∈ symmetries) :
    (∀ p q, sqDist (f p) (f q) = sqDist p q) ∧ f (0, 0) = (0, 0) := by
  simp only [symmetries, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun p q => rfl, rfl⟩
  · exact ⟨S2_4191843_rot, S2_4191843_rot0⟩
  · refine ⟨fun p q => ?_, ?_⟩
    · simp only [Function.comp_apply, S2_4191843_rot]
    · simp only [Function.comp_apply, S2_4191843_rot0]
  · exact ⟨S2_4191843_refl, S2_4191843_refl0⟩
  · refine ⟨fun p q => ?_, ?_⟩
    · simp only [Function.comp_apply, S2_4191843_rot, S2_4191843_refl]
    · simp only [Function.comp_apply, S2_4191843_rot0, S2_4191843_refl0]
  · refine ⟨fun p q => ?_, ?_⟩
    · simp only [Function.comp_apply, S2_4191843_rot, S2_4191843_refl]
    · simp only [Function.comp_apply, S2_4191843_rot0, S2_4191843_refl0]

theorem OMA.solution : type_of% @OMA.S_mse_4191843.main := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs1 : 45 / 26 ≤ Real.sqrt 3 := by nlinarith
  let φ : ℝ → ℝ := fun θ =>
    sqDist (2 - Real.sqrt 3 + (Real.sqrt 3 - 3 / 2) * Real.cos θ,
      (Real.sqrt 3 - 3 / 2) * Real.sin θ) circumcenter
  have hcont : Continuous φ := by
    simp only [φ, sqDist, circumcenter]; fun_prop
  have h0 : φ 0 = 7 / 4 := by
    simp only [φ, sqDist, circumcenter, Real.cos_zero, Real.sin_zero]
    linear_combination (1 / 4) * hs
  have hpi : φ (Real.pi / 2) ≤ 1 := by
    simp only [φ, sqDist, circumcenter, Real.cos_pi_div_two, Real.sin_pi_div_two]
    nlinarith
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' Real.pi_div_two_pos.le hcont.continuousOn
    (show (1 : ℝ) ∈ Set.Icc (φ (Real.pi / 2)) (φ 0) from ⟨hpi, by rw [h0]; norm_num⟩)
  refine ⟨(2 - Real.sqrt 3 + (Real.sqrt 3 - 3 / 2) * Real.cos θ,
      (Real.sqrt 3 - 3 / 2) * Real.sin θ), ?_⟩
  intro f hf
  obtain ⟨hiso, h00⟩ := S2_4191843_sym f hf
  refine ⟨?_, ?_, ?_⟩
  · rw [hiso]
    simp only [sqDist, incenter, inradius]
    linear_combination (Real.sqrt 3 - 3 / 2) ^ 2 * Real.sin_sq_add_cos_sq θ
  · rw [hiso]; exact hθ
  · calc sqDist (f _) (0, 0) = sqDist (f _) (f (0, 0)) := by rw [h00]
      _ = _ := hiso _ _
