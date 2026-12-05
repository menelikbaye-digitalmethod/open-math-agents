import OMAStatements.S_oeis_a195350
import Mathlib

namespace OMA.A195350proof

open OMA.S_oeis_a195350 PowerSeries

noncomputable def α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

lemma α_cube : α ^ 3 = 2 := by
  unfold α
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma α_pos : 0 < α := by unfold α; positivity

lemma α_lo : (1.259921 : ℝ) < α := by
  by_contra h; push Not at h
  have := pow_le_pow_left₀ α_pos.le h 3
  rw [α_cube] at this; norm_num at this

lemma α_hi : α < 1.259922 := by
  by_contra h; push Not at h
  have := pow_le_pow_left₀ (by norm_num) h 3
  rw [α_cube] at this; norm_num at this

noncomputable def θ : ℝ := 1 / (α - 1)

lemma θ_eq : θ = α ^ 2 + α + 1 := by
  unfold θ
  have h : α - 1 ≠ 0 := by linarith [α_lo]
  field_simp
  linear_combination (-1 : ℝ) * α_cube

lemma θ_lo : (3.847321 : ℝ) < θ := by rw [θ_eq]; nlinarith [α_lo, α_hi]
lemma θ_hi : θ < 3.847326 := by rw [θ_eq]; nlinarith [α_lo, α_hi]

lemma key (x : ℝ) : x / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) = x * θ := by
  unfold θ α; ring

lemma f2 : a301483 2 = 3 := by
  rw [show a301483 2 = ⌊((a301483 1 : ℤ) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋ from rfl,
    show a301483 1 = 1 from rfl, key, Int.floor_eq_iff]
  constructor <;> push_cast <;> nlinarith [θ_lo, θ_hi]

lemma f3 : a301483 3 = 11 := by
  rw [show a301483 3 = ⌊((a301483 2 : ℤ) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋ from rfl,
    f2, key, Int.floor_eq_iff]
  constructor <;> push_cast <;> nlinarith [θ_lo, θ_hi]

lemma f4 : a301483 4 = 42 := by
  rw [show a301483 4 = ⌊((a301483 3 : ℤ) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋ from rfl,
    f3, key, Int.floor_eq_iff]
  constructor <;> push_cast <;> nlinarith [θ_lo, θ_hi]

lemma c2 : a303647 2 = 5 := by
  rw [show a303647 2 = ⌈((a303647 1 : ℤ) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) + 1⌉ from rfl,
    show a303647 1 = 1 from rfl, key, Int.ceil_eq_iff]
  constructor <;> push_cast <;> nlinarith [θ_lo, θ_hi]

lemma coeffs : a 4 = 37 ∧ a195339 0 = 1 := by
  set D : ℚ⟦X⟧ := 1 - 4 * X + 2 * X ^ 3 + X ^ 4 with hD
  have hc : constantCoeff D ≠ 0 := by simp [hD]
  have hDG : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D hc
  set G := D⁻¹
  have hexp : D * G = G - C 4 * (X ^ 1 * G) + C 2 * (X ^ 3 * G) + X ^ 4 * G := by
    rw [hD]; simp only [map_ofNat]; ring
  rw [hexp] at hDG
  have e : ∀ k, coeff k (G - C 4 * (X ^ 1 * G) + C 2 * (X ^ 3 * G) + X ^ 4 * G) = coeff k (1 : ℚ⟦X⟧) :=
    fun k => by rw [hDG]
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one] at e0 e1 e2 e3 e4
  norm_num at e0 e1 e2 e3 e4
  have ha : a 4 = coeff 4 (G - C 3 * (X ^ 1 * G) - X ^ 2 * G) := by
    unfold a; congr 1; simp only [map_ofNat]; ring
  rw [ha]
  simp only [map_sub, coeff_C_mul, coeff_X_pow_mul']
  norm_num
  constructor
  · linarith
  · unfold a195339; rw [coeff_zero_eq_constantCoeff_apply]; exact e0

theorem a195350_false : ¬ (type_of% @OMA.S_oeis_a195350.main) := by
  intro h
  have h4 := h 4 (le_refl _)
  obtain ⟨ha, hb⟩ := coeffs
  rw [ha, show 4 - 2 = 2 from rfl, show 4 - 4 = 0 from rfl, f4, c2, hb] at h4
  norm_num at h4

end OMA.A195350proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195350.main) := OMA.A195350proof.a195350_false
