import OMAStatements.S_mo_433249
import Mathlib

open OMA.S_mo_433249 in
theorem OMA.solution : type_of% @OMA.S_mo_433249.main := by
  have key : ∀ d : ℂ, ((∃ u v : ℂ, closureBracket d 1 0 u v ≠ 0) ∧
      ∃ c : ℂ, ∀ x y u v : ℂ, closureBracket d x y u v = (x + c * y) * closureBracket d 1 0 u v) ↔ d ^ 2 = 1 := by
    intro d
    constructor
    · rintro ⟨⟨u, v, h⟩, c, hc⟩
      have e1 := hc 0 1 1 0
      have e2 := hc 0 1 0 1
      simp only [closureBracket] at e1 e2
      have e1' : d = c * d ^ 2 := by linear_combination e1
      have e2' : d ^ 2 = c * d := by linear_combination e2
      have hd : d ≠ 0 := by
        intro h0
        apply h
        simp [closureBracket, h0]
      have hcd : c * d = 1 := by
        apply mul_left_cancel₀ hd
        linear_combination -e1'
      linear_combination e2' + hcd
    · intro h
      refine ⟨⟨1, 0, ?_⟩, d, ?_⟩
      · intro h0
        simp only [closureBracket] at h0
        have h2 : d ^ 2 = 0 := by linear_combination h0
        rw [h2] at h
        exact zero_ne_one h
      · intro x y u v
        simp only [closureBracket]
        linear_combination (-(y * u * d)) * h
  intro a ha
  have hb : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hbw : a ^ 2 * (a ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hb
  have h1 : oneDimensional a ↔ (loopValue a) ^ 2 = 1 := key (loopValue a)
  rw [h1]
  simp only [loopValue]
  generalize (a ^ 2)⁻¹ = w at hbw ⊢
  constructor
  · intro h
    have H : (a ^ 2) ^ 4 + (a ^ 2) ^ 2 + 1 = 0 := by
      linear_combination (a ^ 2) ^ 2 * h - (2 * (a ^ 2) ^ 2 + a ^ 2 * w + 1) * hbw
    have h12 : a ^ 12 = 1 := by linear_combination (a ^ 4 - 1) * H
    refine ⟨h12, fun h4 => ?_⟩
    have E1 : (a ^ 2) ^ 2 = 1 := by linear_combination h4
    have hw : w = a ^ 2 := by linear_combination (-w) * E1 + a ^ 2 * hbw
    rw [hw] at h
    have h3 : (3 : ℂ) = 0 := by linear_combination h - 4 * E1
    norm_num at h3
  · rintro ⟨h12, h4⟩
    have hm : (a ^ 4 - 1) * (a ^ 8 + a ^ 4 + 1) = 0 := by linear_combination h12
    have hne : a ^ 4 - 1 ≠ 0 := fun h => h4 (sub_eq_zero.1 h)
    have H0 := (mul_eq_zero.1 hm).resolve_left hne
    have H : (a ^ 2) ^ 4 + (a ^ 2) ^ 2 + 1 = 0 := by linear_combination H0
    have h5 : (a ^ 2) ^ 2 * ((-(a ^ 2 + w)) ^ 2) = (a ^ 2) ^ 2 * 1 := by
      linear_combination H + (2 * (a ^ 2) ^ 2 + a ^ 2 * w + 1) * hbw
    exact mul_left_cancel₀ (pow_ne_zero 2 hb) h5
