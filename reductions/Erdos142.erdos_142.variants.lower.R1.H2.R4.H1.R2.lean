import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2

open Filter

def H1 : Prop :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r 4 N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (2 + ε)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (2 + ε)

lemma free_of_no_progression {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    S.IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]
        rintro _ ⟨i, -, rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi ↦ hsub (hmem i hi)⟩).elim

lemma log_on_block {j x : ℕ} (hl : 4 * 4 ^ j < x) (hu : x ≤ 5 * 4 ^ j) :
    Nat.log 4 x = j + 1 := by
  have hp : 0 < (4 : ℕ) ^ j := by positivity
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_succ]
    omega
  · rw [pow_succ, pow_succ]
    omega

lemma summable_on_blocks {A : Set ℕ} (B : ℕ → Finset ℕ)
    (hsub : ∀ j, B j ⊆ Finset.Icc 1 (4 ^ j))
    (hcover : ∀ x : A, ∃ p : (j : ℕ) × ↥(B j), x.val = 4 * 4 ^ p.1 + p.2.val)
    (hs : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j)) :
    Summable (A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n)) := by
  classical
  let w (p : (j : ℕ) × ↥(B j)) : ℝ := ((p.1 + 1 : ℕ) : ℝ) / (4 : ℝ) ^ p.1
  have hw : Summable w := by
    apply (summable_sigma_of_nonneg (f := w) (fun p ↦ by dsimp [w]; positivity)).2
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    apply hs.congr
    intro j
    simp [w, tsum_fintype] <;> ring
  choose pick hpick using hcover
  have hinj : Function.Injective pick := by
    intro x y h
    apply Subtype.ext
    rw [hpick x, hpick y, h]
  apply summable_subtype_iff_indicator.mp
  apply Summable.of_nonneg_of_le _ _ (hw.comp_injective hinj)
  · intro x
    change 0 ≤ (Nat.log 4 x.val : ℝ) / x.val
    positivity
  · intro x
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hsub _ (pick x).2.property)
    have hx := hpick x
    let j := (pick x).1
    have hl : 4 * 4 ^ j < x.val := by dsimp [j]; omega
    have hu : x.val ≤ 5 * 4 ^ j := by dsimp [j]; omega
    have hpow : (4 : ℝ) ^ j ≤ x.val := by exact_mod_cast (show 4 ^ j ≤ x.val by omega)
    have hpos : 0 < (x.val : ℝ) := by exact_mod_cast (show 0 < x.val by omega)
    change (Nat.log 4 x.val : ℝ) / x.val ≤ ((j + 1 : ℕ) : ℝ) / (4 : ℝ) ^ j
    rw [log_on_block hl hu]
    exact (div_le_div_iff₀ hpos (by positivity)).2
      (mul_le_mul_of_nonneg_left hpow (by positivity))

lemma summable_block_masses {k : ℕ} (B : ℕ → Finset ℕ)
    (hcard : ∀ j, (B j).card ≤ Erdos142.r k (4 ^ j))
    {C ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ᶠ N : ℕ in atTop,
      (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (2 + ε)) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ((B j).card : ℝ) / (4 : ℝ) ^ j) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hbound
  have hs : Summable (fun j : ℕ ↦ (2 * C) * ((j : ℝ) ^ (1 + ε))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε)).mul_left (2 * C)
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (2 : ℕ)] with j hN hj
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjpos : 0 < (j : ℝ) := by linarith
  have hpow : j < (4 : ℕ) ^ j := Nat.lt_pow_self (by decide : 1 < 4)
  have hc : ((B j).card : ℝ) ≤ (Erdos142.r k (4 ^ j) : ℝ) := by exact_mod_cast hcard j
  have hr := hN₀ (4 ^ j) (hN.trans hpow.le)
  push_cast at hr
  have hlog4 : 1 < Real.log (4 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 (Real.exp_one_lt_three.trans (by norm_num))
  have hjL : (j : ℝ) ≤ Real.log ((4 : ℝ) ^ j) := by
    rw [Real.log_pow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog4.le hjpos.le
  have hL := hjpos.trans_le hjL
  have hp := Real.rpow_le_rpow hjpos.le hjL (show 0 ≤ 2 + ε by linarith)
  have hprod : ((B j).card : ℝ) * (j : ℝ) ^ (2 + ε) ≤ C * (4 : ℝ) ^ j :=
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans
      ((le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mp (hc.trans hr))
  have heq : (j : ℝ) ^ (2 + ε) = (j : ℝ) * (j : ℝ) ^ (1 + ε) := by
    rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add hjpos, Real.rpow_one]
  rw [heq] at hprod
  simp only [Real.norm_eq_abs, Nat.cast_add_one, abs_of_nonneg (show
    0 ≤ ((j : ℝ) + 1) * ((B j).card : ℝ) / (4 : ℝ) ^ j by positivity)]
  calc
    _ ≤ (2 * (j : ℝ)) * ((B j).card : ℝ) / (4 : ℝ) ^ j := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : (j : ℝ) + 1 ≤ 2 * j) (Nat.cast_nonneg _))
        (by positivity)
    _ ≤ 2 * C / (j : ℝ) ^ (1 + ε) := by
      apply (div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hjpos _)).2
      nlinarith only [hprod]
    _ = _ := div_eq_mul_inv _ _

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4.H1 := by
  classical
  intro hfour hlong A hsupport hdiv k hk
  by_contra hno
  apply hdiv
  let B (j : ℕ) := (Finset.Icc 1 (4 ^ j)).filter (fun b ↦ 4 * 4 ^ j + b ∈ A)
  have hsub (j : ℕ) : B j ⊆ Finset.Icc 1 (4 ^ j) := Finset.filter_subset _ _
  have hcard (j : ℕ) : (B j).card ≤ Erdos142.r k (4 ^ j) := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4.card_le_maxCard (hsub j)
    apply free_of_no_progression (by omega)
    rintro ⟨a, d, hd, hm⟩
    apply hno
    refine ⟨4 * 4 ^ j + a, d, hd, fun i hi ↦ ?_⟩
    have hb : a + i * d ∈ B j := hm i hi
    simpa only [Nat.add_assoc] using (Finset.mem_filter.mp hb).2
  apply summable_on_blocks B hsub
  · intro x
    obtain ⟨j, hl, hu⟩ := hsupport x.val x.property
    have hx : 4 * 4 ^ j + (x.val - 4 * 4 ^ j) = x.val := by omega
    have hb : x.val - 4 * 4 ^ j ∈ B j := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hx]
      exact x.property
    exact ⟨⟨j, ⟨_, hb⟩⟩, hx.symm⟩
  · have hbound : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
        (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (2 + ε) := by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact hfour
      · exact hlong k (by omega)
    obtain ⟨C, ε, _, hε, hbound'⟩ := hbound
    exact summable_block_masses B hcard hε hbound'

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2

