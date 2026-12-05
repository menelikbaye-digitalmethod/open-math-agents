import OMAStatements.S_mo_468413

-- Credit: @marcusbuffett

open Polynomial OMA.S_mo_468413
open scoped BigOperators

private lemma sh_coeff (t d i : ℕ) : (shifted t d).coeff i =
    ∑ k ∈ Finset.range (t * d), nestedCoeff t d (k + 1) *
      ((-1 : ℤ) ^ (t * d - (k + 1) - i) * ((t * d - (k + 1)).choose i : ℤ)) := by
  simp only [shifted, nestedPoly, sum_comp, mul_comp, C_comp, pow_comp, X_comp,
    finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]

private def v42 : Fin 8 → ℤ
  | 4 => 10 | 5 => 45 | 6 => 70 | 7 => 35 | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma comp_vals :
    (∀ k : Fin 8, nestedCoeff 4 2 (k.1 + 1) = v42 k) ∧
    (∀ k : Fin 6, 2 < 6 - (k.1 + 1) → nestedCoeff 3 2 (k.1 + 1) = 0) ∧
    (shifted 3 2).coeff 0 = 1 ∧ (shifted 3 2).coeff 2 = 6 ∧
    (shifted 3 8).coeff 0 = 1 ∧ (shifted 3 8).coeff 1 = 140 ∧ (shifted 3 8).coeff 2 = 20485 := by
  simp only [sh_coeff, nestedCoeff, Nat.choose_eq_fast_choose]
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_468413.main := by
  obtain ⟨hf42, hd32, hc32_0, hc32_2, hc38_0, hc38_1, hc38_2⟩ := comp_vals
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · let z : ℂ := ⟨-7 / 4, Real.sqrt 7 / 4⟩
    have hq : (10 : ℂ) * z ^ 2 + 35 * z + 35 = 0 := by
      apply Complex.ext
      · norm_num [z, sq, Complex.mul_re, Complex.mul_im]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
      · norm_num [z, sq, Complex.mul_re, Complex.mul_im]; ring
    have hp : nestedPoly 4 2 = C 10 * X ^ 3 + C 45 * X ^ 2 + C 70 * X + C 35 := by
      unfold nestedPoly
      rw [show (4 * 2 : ℕ) = 8 from rfl, ← Fin.sum_univ_eq_sum_range]
      simp [hf42, Fin.sum_univ_eight, v42]
    have hz : ((nestedPoly 4 2).map (Int.castRingHom ℂ)).IsRoot z := by
      change ((nestedPoly 4 2).map (Int.castRingHom ℂ)).eval z = 0
      rw [hp]; trans (z + 1) * (10 * z ^ 2 + 35 * z + 35)
      · norm_num [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]; ring
      · rw [hq, mul_zero]
    have him := h 4 2 (by decide) (by decide) ⟨2, rfl⟩ z hz
    have : 0 < z.im := by change 0 < Real.sqrt 7 / 4; positivity
    exact this.ne' him
  · have hdeg : (shifted 3 2).natDegree = 2 := by
      refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) (by omega)
      rw [sh_coeff]; refine Finset.sum_eq_zero fun k hk => ?_
      by_cases hk' : 2 < 6 - (k + 1)
      · simp [hd32 ⟨k, Finset.mem_range.mp hk⟩ hk']
      · rw [Nat.choose_eq_zero_of_lt (by omega : 3 * 2 - (k + 1) < i)]; simp
    have htr : (shifted 3 2).natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (.inr (by omega))
    have he := h 3 2 (by decide) (by decide) 0 (Nat.zero_le _)
    norm_num [htr, hdeg, hc32_0, hc32_2] at he
  · have hd2 : 2 ≤ (shifted 3 8).natDegree := le_natDegree_of_ne_zero (by omega)
    have he := h 3 8 (by decide) (by decide) 1 one_pos (by omega)
    norm_num [hc38_0, hc38_1, hc38_2] at he
