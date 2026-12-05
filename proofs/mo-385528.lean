import OMAStatements.S_mo_385528
import Mathlib

open OMA.S_mo_385528 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385528.main) := by
  intro h
  let d : ZMod 3 × ZMod 3 → ℂ := fun w => if w = 0 then 1 else 0
  have h0 := h (ZMod 3) (by rw [ZMod.ringChar_zmod_n]; norm_num) 2
    (by rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide)
    ZMod.stdAddChar
    (by
      intro h1
      exact absurd (ZMod.injective_stdAddChar (show (ZMod.stdAddChar : AddChar (ZMod 3) ℂ) 1 = ZMod.stdAddChar 0 by
        rw [h1, AddChar.one_apply, AddChar.one_apply])) (by decide))
    (3 / 2) 3 (by norm_num) (by norm_num) (by norm_num) d
  have hf : ∀ z, S_mo_385528.fourier (2 : ZMod 3) ZMod.stdAddChar d z = 1 / 3 := by
    intro z
    simp [S_mo_385528.fourier, d, tr, mul, ZMod.card] <;> norm_num
  have hl : lpNorm 3 (S_mo_385528.fourier (2 : ZMod 3) ZMod.stdAddChar d) = (1 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
    unfold lpNorm
    simp only [hf, norm_div, norm_one, Complex.norm_ofNat, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
    have h3 : (1 / 3 : ℝ) ^ (3 : ℝ) = 1 / 27 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h3]; norm_num
  have hr : lpNorm (3 / 2) d = 1 := by
    unfold lpNorm d
    have h1 : ∀ w : ZMod 3 × ZMod 3, ‖if w = 0 then (1 : ℂ) else 0‖ ^ (3 / 2 : ℝ) = if w = 0 then 1 else 0 := by
      intro w; split_ifs <;> simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    simp [h1]
  rw [hl, hr, ZMod.card] at h0
  push_cast at h0
  refine absurd h0 (not_le.mpr ?_)
  rw [mul_one, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
