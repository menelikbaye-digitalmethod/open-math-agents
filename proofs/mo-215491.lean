import OMAStatements.S_mo_215491

namespace OMA.P_mo_215491

lemma rpow_mem {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t) :
    a ^ t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg ha.1 t, Real.rpow_le_one ha.1 ha.2 ht.le⟩

lemma one_sub_mem {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : 1 - a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [ha.2], by linarith [ha.1]⟩

lemma pow_inv_pow {a n : ℝ} (ha : 0 ≤ a) (hn : 0 < n) : (a ^ (1 / n)) ^ n = a := by
  rw [one_div, Real.rpow_inv_rpow ha hn.ne']

lemma pow_pow_inv {a n : ℝ} (ha : 0 ≤ a) (hn : 0 < n) : (a ^ n) ^ (1 / n) = a := by
  rw [one_div, Real.rpow_rpow_inv ha hn.ne']

end OMA.P_mo_215491

open OMA.S_mo_215491 OMA.P_mo_215491 in
theorem OMA.solution : type_of% @OMA.S_mo_215491.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp0 hp1 x hx
    have hden : 0 < 1 - (1 - p) * x := by nlinarith [hx.1, hx.2]
    have hmem : A1 p x ∈ Set.Icc (0 : ℝ) 1 := by
      unfold A1
      constructor
      · exact div_nonneg (by linarith [hx.2]) hden.le
      · rw [div_le_one hden]; nlinarith [hx.1]
    refine ⟨hmem, ?_⟩
    unfold A1
    have h1 : 1 - (1 - x) / (1 - (1 - p) * x) = p * x / (1 - (1 - p) * x) := by
      rw [eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']; ring
    have h2 : 1 - (1 - p) * ((1 - x) / (1 - (1 - p) * x)) = p / (1 - (1 - p) * x) := by
      rw [eq_div_iff hden.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hden.ne']; ring
    rw [h1, h2, div_div_div_cancel_right₀ hden.ne']
    field_simp
  · intro n hn x hx
    have hu := one_sub_mem hx
    have hv := rpow_mem hu (one_div_pos.mpr hn)
    have hw := one_sub_mem hv
    have hz := rpow_mem hw hn
    have hmem : A2 n x ∈ Set.Icc (0 : ℝ) 1 := one_sub_mem hz
    refine ⟨hmem, ?_⟩
    unfold A2
    rw [sub_sub_cancel, pow_pow_inv hw.1 hn, sub_sub_cancel, pow_inv_pow hu.1 hn, sub_sub_cancel]
  · intro n hn x hx
    have hu := rpow_mem hx hn
    have hw := one_sub_mem hu
    have hmem : A3 n x ∈ Set.Icc (0 : ℝ) 1 := rpow_mem hw (one_div_pos.mpr hn)
    refine ⟨hmem, ?_⟩
    unfold A3
    rw [pow_inv_pow hw.1 hn, sub_sub_cancel, pow_pow_inv hx.1 hn]
