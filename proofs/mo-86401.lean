import OMAStatements.S_mo_86401
import Mathlib

open OMA.S_mo_86401

lemma S2_86401_one (θ : ℝ) (h : Real.cos (3 * θ) = -1 / 2) :
    (2 * Real.cos θ) ^ 3 - 3 * (2 * Real.cos θ) + 1 = 0 := by
  rw [Real.cos_three_mul] at h
  linear_combination 2 * h

lemma S2_86401_cubic (m : ℕ) (hm : Real.cos (2 * m * Real.pi / 7) ≠ 1) :
    (2 * Real.cos (2 * m * Real.pi / 7)) ^ 3 + (2 * Real.cos (2 * m * Real.pi / 7)) ^ 2
      - 2 * (2 * Real.cos (2 * m * Real.pi / 7)) - 1 = 0 := by
  set θ := 2 * m * Real.pi / 7 with hθ
  have h4 : Real.cos (2 * (2 * θ)) = Real.cos (3 * θ) := by
    have : 2 * (2 * θ) = (m : ℝ) * (2 * Real.pi) - 3 * θ := by rw [hθ]; ring
    rw [this, Real.cos_nat_mul_two_pi_sub]
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul] at h4
  have hx : Real.cos θ - 1 ≠ 0 := sub_ne_zero.mpr hm
  have : (Real.cos θ - 1) * (8 * Real.cos θ ^ 3 + 4 * Real.cos θ ^ 2 - 4 * Real.cos θ - 1) = 0 := by
    linear_combination h4
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hx
  · linear_combination h

lemma S2_86401_z (c : ℝ) (h : c ^ 3 + c ^ 2 - 2 * c - 1 = 0) :
    (3 / c + 2) ^ 3 - 21 * (3 / c + 2) + 7 = 0 := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at h
  have e : (3 / c + 2) ^ 3 - 21 * (3 / c + 2) + 7 = -27 * (c ^ 3 + c ^ 2 - 2 * c - 1) / c ^ 3 := by
    field_simp; ring
  rw [e, h]; simp

lemma S2_86401_ne (m : ℕ) (h1 : m ≠ 0) (h2 : m < 7) : Real.cos (2 * m * Real.pi / 7) ≠ 1 := by
  rw [Ne, Real.cos_eq_one_iff]
  rintro ⟨n, hn⟩
  have : ((7 * n : ℤ) : ℝ) = (m : ℤ) := by
    push_cast
    have := Real.pi_pos
    nlinarith [hn]
  have h' : 7 * n = (m : ℤ) := by exact_mod_cast this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_86401.main := by
  refine ⟨?_, ?_⟩
  · intro k hk
    apply S2_86401_one
    rcases hk with rfl | rfl | rfl
    · have : 3 * ((2 : ℕ) * Real.pi / 9) = Real.pi - Real.pi / 3 := by push_cast; ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    · have : 3 * ((4 : ℕ) * Real.pi / 9) = Real.pi / 3 + Real.pi := by push_cast; ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
    · have : 3 * ((8 : ℕ) * Real.pi / 9) = (Real.pi - Real.pi / 3) + 2 * Real.pi := by push_cast; ring
      rw [this, Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · intro k hk
    apply S2_86401_z
    rcases hk with rfl | rfl | rfl
    · have e : ((2 : ℕ) : ℝ) * Real.pi / 7 = 2 * ((1 : ℕ) : ℝ) * Real.pi / 7 := by push_cast; ring
      rw [e]; exact S2_86401_cubic 1 (S2_86401_ne 1 (by norm_num) (by norm_num))
    · have e : ((4 : ℕ) : ℝ) * Real.pi / 7 = 2 * ((2 : ℕ) : ℝ) * Real.pi / 7 := by push_cast; ring
      rw [e]; exact S2_86401_cubic 2 (S2_86401_ne 2 (by norm_num) (by norm_num))
    · have e : ((8 : ℕ) : ℝ) * Real.pi / 7 = 2 * ((4 : ℕ) : ℝ) * Real.pi / 7 := by push_cast; ring
      rw [e]; exact S2_86401_cubic 4 (S2_86401_ne 4 (by norm_num) (by norm_num))
