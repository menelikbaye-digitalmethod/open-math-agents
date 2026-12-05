import OMAStatements.S_mo_229298
import Mathlib
open OMA.S_mo_229298 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_229298.main := by
  intro C hC M
  obtain ⟨k,hk⟩ := exists_nat_gt (3*C + M + 2)
  have hk1 : (1:ℝ) ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  let N := k^4
  have hkN : k ≤ N := Nat.le_self_pow (by decide) k
  have hN : (1:ℝ) ≤ N := le_trans hk1 (by exact_mod_cast hkN)
  have hn : 0 < (N:ℝ) := by linarith
  let a : ℝ := 1/(N:ℝ)^3
  have ha : 0 < a := by dsimp [a]; positivity
  have he : a*(N:ℝ)^2 = 1/N := by dsimp [a]; field_simp
  have hi : 1/(N:ℝ) ≤ 1 := (div_le_one hn).2 hN
  let e : ℕ ↪ ℤ × ℤ := ⟨fun i => ((i:ℤ), (0:ℤ)), by
    intro i j h
    have hh : (i:ℤ) = (j:ℤ) := congrArg Prod.fst h
    exact_mod_cast hh⟩
  refine ⟨N, lt_of_lt_of_le (?_ : M < k) hkN, (show 0 < k^4 by positivity), a, ha, he.le.trans (hi.trans hN), (Finset.range N).map e, ?_, ?_⟩
  · exact_mod_cast (show (M:ℝ) < k by linarith)
  · intro p hp
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hp
    change 0 ≤ (i:ℤ) ∧ (i:ℤ) ≤ (N:ℤ) ∧ 0 ≤ (0:ℤ) ∧ (0:ℤ) ≤ (N:ℤ) ∧ ∃ x ∈ Set.Icc (0:ℝ) (N:ℝ), (((i:ℤ):ℝ)-x)^2 + (((0:ℤ):ℝ) - a*x^2)^2 ≤ (1/(N:ℝ))^2
    have h := (Finset.mem_range.mp hi').le
    refine ⟨by simp, by exact_mod_cast h, le_rfl, by simp, i, ⟨by positivity, by exact_mod_cast h⟩, ?_⟩
    simp only [Int.cast_natCast, Int.cast_zero, sub_self, show (0:ℝ)^2 = 0 by norm_num, zero_sub, neg_sq, zero_add]
    apply pow_le_pow_left₀ (by positivity)
    rw [← he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _) ha.le
  · have hl : length a N ≤ 3*(N:ℝ) := by
      unfold length
      calc
        _ ≤ ∫ x in (0:ℝ)..(N:ℝ), (3:ℝ) := by
          apply intervalIntegral.integral_mono_on hn.le
          · apply Continuous.intervalIntegrable; fun_prop
          · exact continuous_const.intervalIntegrable ..
          · intro x hx
            have hx1 : a*x ≤ 1 := calc
              _ ≤ a*(N:ℝ) := by gcongr; exact hx.2
              _ ≤ a*(N:ℝ)^2 := by gcongr; nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hN)]
              _ ≤ 1 := he.le.trans hi
            apply Real.sqrt_le_iff.mpr
            constructor
            · norm_num
            · nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 1+a*x by positivity [hx.1])]
        _ = _ := by simp; ring
    have hr : (N:ℝ)^(3/4:ℝ) = (k:ℝ)^3 := by
      simp only [N, Nat.cast_pow]
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num
    simp only [Finset.card_map, Finset.card_range, hr]
    have hd := (div_le_iff₀ hn).2 hl
    have hkbig : C*((k:ℝ)^3 + 3) < (k:ℝ)^4 := by
      have : (k:ℝ)^3 ≥ k := by nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show 0 ≤ (k:ℝ)^2+k by positivity)]
      nlinarith [mul_pos (show 0 < (k:ℝ)-C-1 by linarith [Nat.cast_nonneg (α := ℝ) M]) (show 0 < (k:ℝ)^3 by positivity)]
    have hd' : (k:ℝ)^3 + length a N / (N:ℝ) ≤ (k:ℝ)^3 + 3 := by linarith
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd' hC.le)
    simpa only [N, Nat.cast_pow] using hkbig
