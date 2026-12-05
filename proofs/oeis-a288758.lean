import OMAStatements.S_oeis_a288758

open Finset OMA.S_oeis_a288758

-- Reflect the sum to match the signs in the forward-difference formula.
private theorem alternating_sum (e : ℕ) (x : ℚ) :
    (∑ j ∈ range (e + 1), (-1 : ℚ) ^ j * (x - 2 * (j : ℚ)) ^ e *
      (e.choose j : ℚ)) = 2 ^ e * (e.factorial : ℚ) := by
  let f : ℚ → ℚ := fun t => (2 * t) ^ e
  have hf : f = (2 : ℚ) ^ e • (fun t : ℚ => t ^ e) := by
    funext t
    simp [f, mul_pow]
  have hdiff : ((fwdDiff (1 : ℚ))^[e] f) (x / 2 - (e : ℚ)) =
      2 ^ e * (e.factorial : ℚ) := by
    rw [hf, fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]
    simp
  rw [fwdDiff_iter_eq_sum_shift] at hdiff
  rw [← hdiff, ← sum_range_reflect
    (fun j => (-1 : ℚ) ^ j * (x - 2 * (j : ℚ)) ^ e * (e.choose j : ℚ))]
  refine sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ e := by simpa using hj
  have hchoose : e.choose (e - j) = e.choose j := Nat.choose_symm hj'
  have hpoint : x - 2 * ((e - j : ℕ) : ℚ) = 2 * (x / 2 - (e : ℚ) + (j : ℚ)) := by
    rw [Nat.cast_sub hj']
    ring
  simp only [Nat.add_sub_cancel, hchoose, f, hpoint, zsmul_eq_mul,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    nsmul_eq_mul, mul_one]
  ring

private theorem sliceVolume_product (d : ℕ) :
    sliceVolume d =
      (2 : ℚ) ^ d *
        ∏ j ∈ range ((d - 1) / 2), volumeFactor (j + 1) ^ (d - 2 * (j + 1)) := by
  unfold sliceVolume
  dsimp only
  rw [alternating_sum]
  set e := (d - 1) / 2
  have he : d - e + e = d := by dsimp [e]; omega
  have hfac : (e.factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero e
  have hpow : (2 : ℚ) ^ d = (2 : ℚ) ^ (d - e) * (2 : ℚ) ^ e := by
    rw [← pow_add, he]
  rw [hpow]
  field_simp

-- At even degrees the extra factor has exponent zero.
private theorem sliceVolume_product_half (d : ℕ) :
    sliceVolume d =
      (2 : ℚ) ^ d * ∏ j ∈ range (d / 2), volumeFactor (j + 1) ^ (d - 2 * (j + 1)) := by
  rw [sliceVolume_product]
  congr 1
  by_cases h : d / 2 = (d - 1) / 2
  · rw [h]
  · have he : d / 2 = (d - 1) / 2 + 1 := by omega
    conv_rhs => rw [he, prod_range_succ]
    have hz : d - 2 * ((d - 1) / 2 + 1) = 0 := by omega
    rw [hz, pow_zero, mul_one]

private theorem sliceVolume_succ (d : ℕ) :
    sliceVolume (d + 1) =
      sliceVolume d * (2 * ∏ j ∈ range (d / 2), volumeFactor (j + 1)) := by
  rw [sliceVolume_product (d + 1), sliceVolume_product_half d]
  simp only [Nat.add_sub_cancel]
  have hp : (∏ j ∈ range (d / 2), volumeFactor (j + 1) ^ (d + 1 - 2 * (j + 1))) =
      ∏ j ∈ range (d / 2), (volumeFactor (j + 1) ^ (d - 2 * (j + 1)) *
        volumeFactor (j + 1)) := by
    refine prod_congr rfl ?_
    intro j hj
    have hj' := mem_range.mp hj
    rw [show d + 1 - 2 * (j + 1) = d - 2 * (j + 1) + 1 by omega, pow_succ]
  rw [hp, prod_mul_distrib, pow_succ]
  ring

private theorem factor_nonneg (j : ℕ) : 0 ≤ volumeFactor j := by
  unfold volumeFactor
  positivity

private theorem factor_le_one (j : ℕ) : volumeFactor j ≤ 1 := by
  unfold volumeFactor
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)

private theorem sliceVolume_nonneg (d : ℕ) : 0 ≤ sliceVolume d := by
  rw [sliceVolume_product]
  exact mul_nonneg (by positivity) (prod_nonneg fun j _ => pow_nonneg (factor_nonneg _) _)

private theorem sliceVolume_succ_le (d : ℕ) (hd : 6 ≤ d) :
    sliceVolume (d + 1) ≤ sliceVolume d := by
  rw [sliceVolume_succ]
  refine mul_le_of_le_one_right (sliceVolume_nonneg d) ?_
  have hprod : (∏ j ∈ range (d / 2), volumeFactor (j + 1)) ≤
      ∏ j ∈ range 3, volumeFactor (j + 1) := by
    refine prod_le_prod_of_subset_of_le_one (range_mono (by omega)) ?_ ?_
    · exact fun j _ => factor_nonneg (j + 1)
    · exact fun j _ _ => factor_le_one (j + 1)
  have hsmall : 2 * (∏ j ∈ range 3, volumeFactor (j + 1)) ≤ (1 : ℚ) := by
    norm_num [volumeFactor]
  exact (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans hsmall

theorem OMA.solution : type_of% @OMA.S_oeis_a288758.main := by
  have hdecr : ∀ d : ℕ, 6 ≤ d → a (d + 1) ≤ a d :=
    fun d hd => Int.floor_mono (sliceVolume_succ_le d hd)
  refine ⟨?_, ⟨6, by decide, ?_, ?_, hdecr⟩, ?_⟩
  · norm_num [a, sliceVolume_product, Int.floor_eq_iff, volumeFactor]
  · norm_num [a, sliceVolume_product, Int.floor_eq_iff, volumeFactor]
  · intro d hd hpeak
    apply Int.floor_mono
    interval_cases d <;> norm_num [sliceVolume_product, volumeFactor]
  · intro d hd
    have hanti := antitoneOn_nat_Ici_of_succ_le hdecr
    have h0 : a 15 = 0 := by
      rw [a, Int.floor_eq_iff]
      norm_num [sliceVolume_product, volumeFactor]
    have hle : a d ≤ a 15 := hanti (by decide : 15 ∈ Set.Ici 6) (by
      change 6 ≤ d
      omega) hd
    exact le_antisymm (hle.trans_eq h0) (Int.floor_nonneg.mpr (sliceVolume_nonneg d))
