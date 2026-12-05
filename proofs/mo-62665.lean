import OMAStatements.S_mo_62665
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_62665.main := by
  intro C D U _ _ _ d γ ω I h M n m B B' hn hm hb hb'
  have hz : d (m • B - n • B') = 0 := by simp [hb, hb', smul_smul, Nat.mul_comm]
  have he := h _ hz
  simp only [map_sub, map_nsmul, nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at he
  constructor
  · apply (div_eq_div_iff (by positivity) (by positivity)).2
    linarith
  · have hw : ((ω (γ B) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have ht := AddCircle.coe_zsmul (1 : ℝ) (n := ω (γ B)) (x := (1 : ℝ))
      simpa using ht
    rw [← AddCircle.coe_nsmul]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have heq : (n : ℝ) * ((I B - (ω (γ B) : ℝ)) / n) = I B - (ω (γ B) : ℝ) := by
      field_simp
    rw [show n • ((I B - (ω (γ B) : ℝ)) / n) =
        (n : ℝ) * ((I B - (ω (γ B) : ℝ)) / n) by simp [nsmul_eq_mul], heq]
    rw [AddCircle.coe_sub, hw, sub_zero]
