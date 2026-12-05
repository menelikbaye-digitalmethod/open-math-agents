import OMAReductions.R_oeis_a306861_R1

/-! Factorization of the decimal strings formed by putting ones on both sides
of `10^d / 8 - 1`. -/

-- Credit: @KoaOkano

open OMA.S_oeis_a306861 in
theorem OMA.solution : OMA.R_oeis_a306861_R1.H2 := by
  intro d k hd
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hd
  let Y := 10^(3+t)/8
  have hY : Y = 125*10^t := by dsimp [Y];rw [pow_add];norm_num;omega
  have hpow : 10^(3+t) = 8*Y := by rw [hY,pow_add];ring
  have hp : 0 < (10:ℕ)^t := by positivity
  have hy : 1 ≤ Y := by rw [hY];omega
  have hlen : (Nat.digits 10 (Y-1)).length = 3+t := by
    have hhi := (Nat.digits_length_le_iff (by decide : 1 < 10) (Y-1)).2
      (show Y-1 < 10^(3+t) by rw [hpow];omega)
    have hlo := (Nat.lt_digits_length_iff (by decide : 1 < 10) (Y-1)).2
      (show 10^(2+t) ≤ Y-1 by rw [hY,pow_add];norm_num;omega)
    omega
  have hmod : 10^k%9 = 1 := by rw [Nat.pow_mod];norm_num
  have hk : 0 < (10:ℕ)^k := by positivity
  have hr : 10^k = 9*repunit k+1 := by unfold repunit;omega
  change wrap k (Y-1) = (8*repunit k+1)*(Y*10^k-1)
  rw [wrap,hlen,pow_add (10:ℕ) (3+t) k,hpow]
  have hp' : 1 ≤ Y*10^k := Nat.succ_le_of_lt (Nat.mul_pos (by omega) hk)
  zify [hy,hp']
  have hz : ((10:ℤ)^k) = 9*(repunit k : ℤ)+1 := by exact_mod_cast hr
  linear_combination -hz
