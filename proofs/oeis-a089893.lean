import OMAStatements.S_oeis_a089893

namespace OMA.S_oeis_a089893

open Finset Filter Topology

private lemma shift_product (s k n : ℕ) :
    bitProduct s (2 ^ k * n) = bitProduct (s + k) n := by
  simp [bitProduct, List.map_map, Function.comp_def, Nat.add_left_comm,
    Nat.add_comm]

private lemma odd_product (s n : ℕ) :
    bitProduct s (2 * n + 1) = Nat.fermatNumber s * bitProduct (s + 1) n := by
  rw [bitProduct, Nat.bitIndices_two_mul_add_one]
  simp [bitProduct, List.map_map, Function.comp_def, Nat.add_left_comm,
    Nat.add_comm]

private lemma trailing_ones (s k n : ℕ) :
    bitProduct s (2 ^ k * n + (2 ^ k - 1)) =
      (∏ i ∈ range k, Nat.fermatNumber (s + i)) * bitProduct (s + k) n := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    have hk : 0 < (2 : ℕ) ^ k := by positivity
    have hi : 2 ^ (k + 1) * n + (2 ^ (k + 1) - 1) =
        2 * (2 ^ k * n + (2 ^ k - 1)) + 1 := by
      simp only [pow_succ', Nat.mul_assoc]
      omega
    rw [hi, odd_product, ih, prod_range_succ']
    simp only [Nat.add_zero]
    have hs : s + (k + 1) = s + 1 + k := by omega
    rw [hs]
    have hprod : (∏ i ∈ range k, Nat.fermatNumber (s + 1 + i)) =
        ∏ i ∈ range k, Nat.fermatNumber (s + (i + 1)) := by
      apply prod_congr rfl
      intro i _
      congr 1
      omega
    rw [hprod]
    ring

private lemma fermat_mod_four (i : ℕ) (hi : 0 < i) :
    Nat.fermatNumber i ≡ 1 [MOD 4] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hk : 2 ≤ (2 : ℕ) ^ i :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ i from hi)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hk
  have hz : (2 : ZMod 4) ^ 2 = 0 := by decide
  rw [Nat.fermatNumber, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hk,
    pow_add, hz, zero_mul, zero_add]

private lemma product_mod_four (s n : ℕ) (hs : 0 < s) :
    bitProduct s n ≡ 1 [MOD 4] := by
  unfold bitProduct
  induction n.bitIndices with
  | nil => exact Nat.ModEq.refl _
  | cons i is ih =>
    simp only [List.map_cons, List.prod_cons]
    simpa using (fermat_mod_four (s + i) (by omega)).mul ih

private lemma lower_bound (s n : ℕ) : 2 ^ n ≤ bitProduct s n := by
  unfold bitProduct
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices n]
  induction n.bitIndices with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    apply Nat.mul_le_mul _ ih
    have hpow : (2 : ℕ) ^ i ≤ 2 ^ (s + i) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hpow).trans
      (Nat.le_succ _)

private lemma four_times (n : ℕ) : 4 * a n + 1 = bitProduct 1 n := by
  have hb := lower_bound 1 n
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  have hmod := product_mod_four 1 n (by decide)
  change bitProduct 1 n % 4 = 1 % 4 at hmod
  unfold a
  omega

private theorem power_of_two (k : ℕ) : a (2 ^ k) = 2 ^ (2 ^ (k + 1) - 2) := by
  have h := four_times (2 ^ k)
  simp only [bitProduct, Nat.bitIndices_two_pow, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at h
  have hk : 2 ≤ (2 : ℕ) ^ (k + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ k + 1)
  rw [Nat.add_comm 1 k, Nat.fermatNumber] at h
  have he : (2 : ℕ) ^ (2 ^ (k + 1)) = 4 * 2 ^ (2 ^ (k + 1) - 2) := calc
    _ = 2 ^ (2 + (2 ^ (k + 1) - 2)) := by congr 1; omega
    _ = _ := by rw [pow_add]; rfl
  omega

private def lowerFermats (k : ℕ) : ℕ :=
  ∏ i ∈ range k, Nat.fermatNumber (i + 1)

private lemma lowerFermats_identity (k : ℕ) :
    3 * lowerFermats k + 2 = Nat.fermatNumber (k + 1) := by
  rw [Nat.fermatNumber_eq_prod_add_two, prod_range_succ', Nat.fermatNumber_zero, lowerFermats]
  ring

private lemma upper_block (k n : ℕ) :
    bitProduct 1 (block k n) = Nat.fermatNumber (k + 1) * bitProduct (k + 2) n := by
  have h : block k n = 2 ^ k * (2 * n + 1) := by
    unfold block
    rw [pow_succ]
    ring
  rw [h, shift_product, odd_product]
  have h₁ : 1 + k = k + 1 := by omega
  rw [h₁, show k + 1 + 1 = k + 2 by omega]

private lemma lower_block (k n : ℕ) :
    bitProduct 1 (block k n - 1) = lowerFermats k * bitProduct (k + 2) n := by
  have hpos : 0 < (2 : ℕ) ^ k := by positivity
  have h : block k n - 1 = 2 ^ k * (2 * n) + (2 ^ k - 1) := by
    unfold block
    rw [pow_succ, Nat.mul_assoc]
    omega
  rw [h, trailing_ones]
  have hp : bitProduct (1 + k) (2 * n) = bitProduct (k + 2) n := by
    simpa only [pow_one, show 1 + k + 1 = k + 2 by omega] using shift_product (1 + k) 1 n
  rw [hp, lowerFermats]
  simp only [Nat.add_comm 1]

private lemma bitProduct_positive (s n : ℕ) : 0 < bitProduct s n :=
  (by positivity : 0 < (2 : ℕ) ^ n).trans_le (lower_bound s n)

private lemma lowerFermats_positive (k : ℕ) : 0 < lowerFermats k := by
  unfold lowerFermats
  exact prod_pos (fun i _ => (by decide : 0 < 3).trans_le (Nat.three_le_fermatNumber _))

private lemma constant_ratio (k : ℕ) :
    (Nat.fermatNumber (k + 1) : ℝ) / (lowerFermats k : ℝ) =
      3 * (Nat.fermatNumber (k + 1) : ℝ) / ((Nat.fermatNumber (k + 1) : ℝ) - 2) := by
  have h : (3 : ℝ) * (lowerFermats k : ℝ) + 2 = (Nat.fermatNumber (k + 1) : ℝ) := by
    exact_mod_cast lowerFermats_identity k
  have he : (Nat.fermatNumber (k + 1) : ℝ) - 2 = 3 * (lowerFermats k : ℝ) := by
    linarith
  rw [he, mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]

private theorem shifted_ratio (n t : ℕ) (ht : 1 ≤ t) :
    (4 * (a (2 ^ t * n + 2 ^ (t - 1)) : ℝ) + 1) /
      (4 * (a (2 ^ t * n + 2 ^ (t - 1) - 1) : ℝ) + 1) =
      3 * (Nat.fermatNumber t : ℝ) / ((Nat.fermatNumber t : ℝ) - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hTop : 4 * (a (block k n) : ℝ) + 1 =
      (Nat.fermatNumber (k + 1) : ℝ) * (bitProduct (k + 2) n : ℝ) := by
    exact_mod_cast (four_times (block k n)).trans (upper_block k n)
  have hBot : 4 * (a (block k n - 1) : ℝ) + 1 =
      (lowerFermats k : ℝ) * (bitProduct (k + 2) n : ℝ) := by
    exact_mod_cast (four_times (block k n - 1)).trans (lower_block k n)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  change (4 * (a (block k n) : ℝ) + 1) / (4 * (a (block k n - 1) : ℝ) + 1) = _
  rw [hTop, hBot, mul_div_mul_right _ _ (by exact_mod_cast (bitProduct_positive _ _).ne'),
    constant_ratio]

private lemma block_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (a (block k n) : ℝ) / (a (block k n - 1) : ℝ))
      atTop (𝓝 ((Nat.fermatNumber (k + 1) : ℝ) / (lowerFermats k : ℝ))) := by
  let F : ℝ := Nat.fermatNumber (k + 1)
  let D : ℝ := lowerFermats k
  let H (n : ℕ) : ℝ := bitProduct (k + 2) n
  have hH : Tendsto H atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (2 : ℝ) ^ n)
    · intro n
      dsimp [H]
      exact_mod_cast lower_bound (k + 2) n
    · exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hInv : Tendsto (fun n => (H n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hH
  have hF : Tendsto (fun _ : ℕ => F) atTop (𝓝 F) := tendsto_const_nhds
  have hD : Tendsto (fun _ : ℕ => D) atTop (𝓝 D) := tendsto_const_nhds
  have hD0 : D ≠ 0 := by
    dsimp [D]
    exact_mod_cast (lowerFermats_positive k).ne'
  have hLimit : Tendsto (fun n => (F - (H n)⁻¹) / (D - (H n)⁻¹))
      atTop (𝓝 (F / D)) := by
    have h := (hF.sub hInv).div (hD.sub hInv) (by simpa only [sub_zero])
    change Tendsto (fun n => (F - (H n)⁻¹) / (D - (H n)⁻¹))
      atTop (𝓝 ((F - 0) / (D - 0))) at h
    simpa only [sub_zero] using h
  have hEq (n : ℕ) : (a (block k n) : ℝ) / (a (block k n - 1) : ℝ) =
      (F - (H n)⁻¹) / (D - (H n)⁻¹) := by
    have hTop : 4 * (a (block k n) : ℝ) + 1 = F * H n := by
      dsimp [F, H]
      exact_mod_cast (four_times (block k n)).trans (upper_block k n)
    have hBot : 4 * (a (block k n - 1) : ℝ) + 1 = D * H n := by
      dsimp [D, H]
      exact_mod_cast (four_times (block k n - 1)).trans (lower_block k n)
    have hh : H n ≠ 0 := by
      dsimp [H]
      exact_mod_cast (bitProduct_positive (k + 2) n).ne'
    have normal (c : ℝ) : (c * H n - 1) * (H n)⁻¹ = c - (H n)⁻¹ := by
      rw [sub_mul, mul_assoc, mul_inv_cancel₀ hh, mul_one, one_mul]
    calc
      _ = (4 * (a (block k n) : ℝ)) / (4 * (a (block k n - 1) : ℝ)) :=
        (mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)).symm
      _ = (F * H n - 1) / (D * H n - 1) := by
        rw [show 4 * (a (block k n) : ℝ) = F * H n - 1 by linarith,
          show 4 * (a (block k n - 1) : ℝ) = D * H n - 1 by linarith]
      _ = ((F * H n - 1) * (H n)⁻¹) / ((D * H n - 1) * (H n)⁻¹) :=
        (mul_div_mul_right _ _ (inv_ne_zero hh)).symm
      _ = _ := by rw [normal, normal]
  simpa only [← hEq] using hLimit

private theorem first_limit :
    Tendsto (fun n : ℕ => (a (2 * n + 1) : ℝ) / (a (2 * n) : ℝ)) atTop (𝓝 5) := by
  simpa [block, lowerFermats] using block_limit 0

private theorem second_limit :
    Tendsto (fun n : ℕ => (a (4 * n + 2) : ℝ) / (a (4 * n + 1) : ℝ))
      atTop (𝓝 (17 / 5 : ℝ)) := by
  have hTop (n : ℕ) : block 1 n = 4 * n + 2 := by norm_num [block]
  have hBot (n : ℕ) : block 1 n - 1 = 4 * n + 1 := by rw [hTop]; omega
  simpa [hTop, hBot, lowerFermats, prod_range_succ] using block_limit 1

private theorem third_limit :
    Tendsto (fun n : ℕ => (a (8 * n + 4) : ℝ) / (a (8 * n + 3) : ℝ))
      atTop (𝓝 (257 / 85 : ℝ)) := by
  have hTop (n : ℕ) : block 2 n = 8 * n + 4 := by norm_num [block]
  have hBot (n : ℕ) : 8 * n + 4 - 1 = 8 * n + 3 := by omega
  have hF : Nat.fermatNumber 3 = 257 := by decide
  have hD : lowerFermats 2 = 85 := by decide
  simpa only [hTop, hBot, hF, hD, Nat.cast_ofNat] using block_limit 2

end OMA.S_oeis_a089893

open OMA.S_oeis_a089893 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089893.main :=
  ⟨power_of_two, shifted_ratio, first_limit, second_limit, third_limit⟩
