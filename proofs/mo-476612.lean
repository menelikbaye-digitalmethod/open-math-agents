import OMAStatements.S_mo_476612

namespace OMA.S_mo_476612_Proof

open OMA.S_mo_476612

private noncomputable def badData (T : ℕ) (k : ℕ) : ℝ :=
  if k ≤ T then 1 - (k : ℝ) / (T : ℝ) else 0

private lemma badData_unit {T : ℕ} (hT : 0 < T) : UnitData (badData T) := by
  intro k
  unfold badData
  split_ifs with hk
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkT : (k : ℝ) ≤ T := Nat.cast_le.mpr hk
    constructor
    · have : (k : ℝ) / T ≤ 1 := (div_le_one hTpos).mpr hkT
      linarith
    · have : 0 ≤ (k : ℝ) / T := div_nonneg hk0 hTpos.le
      linarith
  · exact ⟨le_refl 0, zero_le_one⟩

private lemma feasible_bddAbove (p : ℕ → ℝ) (C : ℝ) (t : ℕ) :
    BddAbove {x ∈ Set.Icc (0 : ℝ) 1 | cost p t x ≤ C} :=
  ⟨1, fun _ hx => hx.1.2⟩

private lemma badData_le_threshold {T t : ℕ} (hT : 0 < T) (ht : t < T) :
    badData T t ≤ threshold (badData T) 1 t := by
  unfold threshold
  apply le_csSup (feasible_bddAbove (badData T) 1 t)
  refine ⟨badData_unit hT t, ?_⟩
  unfold cost
  have hzero : ∀ k ∈ Finset.range (t + 1),
      max (badData T t - badData T k) 0 / Real.sqrt ((k : ℝ) + 1) = 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkt : k ≤ t := by omega
    have hle : badData T t ≤ badData T k := by
      unfold badData
      rw [if_pos (by omega), if_pos (by omega)]
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hdiv : (k : ℝ) / T ≤ (t : ℝ) / T :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hkt) hTpos.le
      linarith
    have hmax : max (badData T t - badData T k) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, zero_div]
  rw [Finset.sum_eq_zero hzero]
  norm_num

private lemma badData_threshold_lower {m t : ℕ} (hm : 2 ≤ m)
    (ht1 : 8 * m ^ 4 ≤ t) (ht2 : t < 16 * m ^ 4) :
    badData (16 * m ^ 4) t + 1 / (4 * (m : ℝ)) ≤ threshold (badData (16 * m ^ 4)) 1 t := by
  set T := 16 * m ^ 4
  have hTpos_nat : 0 < T := by positivity
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hTpos_nat
  have hmpos : (0 : ℝ) < m := by positivity
  set x := badData T t + 1 / (4 * (m : ℝ))
  unfold threshold
  apply le_csSup (feasible_bddAbove (badData T) 1 t)
  refine ⟨?_, ?_⟩
  · constructor
    · have h0 := (badData_unit hTpos_nat t).1
      have h1 : (0 : ℝ) ≤ 1 / (4 * (m : ℝ)) := by positivity
      linarith
    · have hpt : badData T t ≤ 1 / 2 := by
        unfold badData
        rw [if_pos (by omega)]
        have ht_real : (8 * m ^ 4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        have hT_real : (T : ℝ) = 16 * (m : ℝ) ^ 4 := by
          dsimp [T]; push_cast; ring
        have hdiv : (1 : ℝ) / 2 ≤ (t : ℝ) / (T : ℝ) := by
          rw [hT_real, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith
      have hδ : 1 / (4 * (m : ℝ)) ≤ 1 / 2 := by
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      dsimp [x]
      linarith
  · unfold cost
    let S := (Finset.range (t + 1)).filter (fun k => t < k + 4 * m ^ 3)
    have hsum_eq :
        ∑ k ∈ Finset.range (t + 1), max (x - badData T k) 0 / Real.sqrt ((k : ℝ) + 1) =
        ∑ k ∈ S, max (x - badData T k) 0 / Real.sqrt ((k : ℝ) + 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hk hnotS
      rw [Finset.mem_filter] at hnotS
      have hkle : k + 4 * m ^ 3 ≤ t := by
        by_contra hlt
        exact hnotS ⟨hk, by omega⟩
      rw [Finset.mem_range] at hk
      have hdiff : x - badData T k ≤ 0 := by
        dsimp [x, badData]
        rw [if_pos (by omega), if_pos (by omega)]
        have hT_real : (T : ℝ) = 16 * (m : ℝ) ^ 4 := by dsimp [T]; push_cast; ring
        have hkle_r : (k : ℝ) + 4 * (m : ℝ) ^ 3 ≤ (t : ℝ) := by exact_mod_cast hkle
        rw [hT_real]
        have hsub : (1 - (t : ℝ) / (16 * (m : ℝ) ^ 4) + 1 / (4 * (m : ℝ))) -
            (1 - (k : ℝ) / (16 * (m : ℝ) ^ 4)) =
            ((k : ℝ) + 4 * (m : ℝ) ^ 3 - (t : ℝ)) / (16 * (m : ℝ) ^ 4) := by
          field_simp
          ring
        rw [hsub]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [max_eq_right hdiff, zero_div]
    rw [hsum_eq]
    have hterm : ∀ k ∈ S,
        max (x - badData T k) 0 / Real.sqrt ((k : ℝ) + 1) ≤ 1 / (8 * (m : ℝ) ^ 3) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hkt, hlow⟩ := hk
      have hnum : max (x - badData T k) 0 ≤ 1 / (4 * (m : ℝ)) := by
        apply max_le _ (by positivity)
        dsimp [x, badData]
        rw [if_pos (by omega), if_pos (by omega)]
        have hdiv : (k : ℝ) / (T : ℝ) ≤ (t : ℝ) / (T : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hTpos.le
        linarith
      have h4m3 : 4 * m ^ 3 ≤ 4 * m ^ 4 := by
        have : m ^ 3 ≤ m ^ 4 := by
          calc m ^ 3 = m ^ 3 * 1 := (mul_one _).symm
            _ ≤ m ^ 3 * m := Nat.mul_le_mul_left _ (by omega)
            _ = m ^ 4 := by ring
        omega
      have hk_ge : 4 * m ^ 4 ≤ k + 1 := by omega
      have hden : 2 * (m : ℝ) ^ 2 ≤ Real.sqrt ((k : ℝ) + 1) := by
        have hsq : (2 * (m : ℝ) ^ 2) ^ 2 ≤ (k : ℝ) + 1 := by
          have : (4 * m ^ 4 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk_ge
          linarith
        calc 2 * (m : ℝ) ^ 2 = Real.sqrt ((2 * (m : ℝ) ^ 2) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt hsq
      calc max (x - badData T k) 0 / Real.sqrt ((k : ℝ) + 1)
          ≤ (1 / (4 * (m : ℝ))) / (2 * (m : ℝ) ^ 2) := by
            apply div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 1 / (8 * (m : ℝ) ^ 3) := by field_simp; ring
    have hcard : S.card ≤ 4 * m ^ 3 := by
      have hsub : S ⊆ Finset.Icc (t + 1 - 4 * m ^ 3) t := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      have h4m3 : 4 * m ^ 3 ≤ 4 * m ^ 4 := by
        have : m ^ 3 ≤ m ^ 4 := by
          calc m ^ 3 = m ^ 3 * 1 := (mul_one _).symm
            _ ≤ m ^ 3 * m := Nat.mul_le_mul_left _ (by omega)
            _ = m ^ 4 := by ring
        omega
      omega
    calc ∑ k ∈ S, max (x - badData T k) 0 / Real.sqrt ((k : ℝ) + 1)
        ≤ ∑ _k ∈ S, (1 / (8 * (m : ℝ) ^ 3)) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (1 / (8 * (m : ℝ) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (m : ℝ) ^ 3) * (1 / (8 * (m : ℝ) ^ 3)) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 1 / 2 := by field_simp; ring
      _ ≤ 1 := by norm_num

private lemma excess_lower {m : ℕ} (hm : 2 ≤ m) :
    2 * (m : ℝ) ^ 3 ≤ excess (badData (16 * m ^ 4)) 1 (16 * m ^ 4) := by
  set T := 16 * m ^ 4
  have hTpos : 0 < T := by positivity
  unfold excess
  have hsub : Finset.Ico (8 * m ^ 4) T ⊆ Finset.range T := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_range]
    exact ht.2
  have hnonneg : ∀ t ∈ Finset.range T, t ∉ Finset.Ico (8 * m ^ 4) T →
      0 ≤ threshold (badData T) 1 t - badData T t := by
    intro t ht _
    rw [Finset.mem_range] at ht
    linarith [badData_le_threshold hTpos ht]
  have hstep1 : ∑ t ∈ Finset.Ico (8 * m ^ 4) T, (threshold (badData T) 1 t - badData T t) ≤
      ∑ t ∈ Finset.range T, (threshold (badData T) 1 t - badData T t) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hstep2 : ∑ _t ∈ Finset.Ico (8 * m ^ 4) T, (1 / (4 * (m : ℝ))) ≤
      ∑ t ∈ Finset.Ico (8 * m ^ 4) T, (threshold (badData T) 1 t - badData T t) := by
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mem_Ico] at ht
    linarith [badData_threshold_lower hm ht.1 ht.2]
  have hcard : (Finset.Ico (8 * m ^ 4) T).card = 8 * m ^ 4 := by
    rw [Nat.card_Ico]
    dsimp [T]
    omega
  have hmpos : (0 : ℝ) < m := by positivity
  calc 2 * (m : ℝ) ^ 3
      = (8 * (m : ℝ) ^ 4) * (1 / (4 * (m : ℝ))) := by field_simp; ring
    _ = ((Finset.Ico (8 * m ^ 4) T).card : ℝ) * (1 / (4 * (m : ℝ))) := by
        rw [hcard]; push_cast; ring
    _ = ∑ _t ∈ Finset.Ico (8 * m ^ 4) T, (1 / (4 * (m : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Finset.Ico (8 * m ^ 4) T, (threshold (badData T) 1 t - badData T t) := hstep2
    _ ≤ ∑ t ∈ Finset.range T, (threshold (badData T) 1 t - badData T t) := hstep1

theorem disproof : ¬ (type_of% @OMA.S_mo_476612.main) := by
  intro hmain
  obtain ⟨d, K, hK, N, hbound⟩ := hmain 1 zero_lt_one
  let Cconst : ℝ := 2 * K * ((16 * (d : ℝ) + 25) ^ d)
  let r : ℕ := max (max N 2) (Nat.ceil Cconst + 1)
  have hr2 : 2 ≤ r := le_trans (le_max_right N 2) (le_max_left _ _)
  have hrN : N ≤ r := le_trans (le_max_left N 2) (le_max_left _ _)
  have hrC : Cconst < (r : ℝ) := by
    have h1 : Cconst ≤ (Nat.ceil Cconst : ℝ) := Nat.le_ceil Cconst
    have h2 : Nat.ceil Cconst + 1 ≤ r := le_max_right _ _
    have h3 : (Nat.ceil Cconst : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h2
    linarith
  let m : ℕ := r ^ (2 * d + 2)
  have hm_ge_r : r ≤ m := by
    dsimp [m]
    exact Nat.le_self_pow (by omega) r
  have hm2 : 2 ≤ m := le_trans hr2 hm_ge_r
  let T : ℕ := 16 * m ^ 4
  have hTN : N ≤ T := by
    have h1 : m ≤ m ^ 4 := Nat.le_self_pow (by omega) m
    have h2 : N ≤ m := le_trans hrN hm_ge_r
    dsimp [T]
    omega
  have hTpos : 0 < T := by positivity
  have hup := hbound T hTN (badData T) (badData_unit hTpos)
  have hlow := excess_lower hm2
  have hsqrt : Real.sqrt (T : ℝ) = 4 * (m : ℝ) ^ 2 := by
    have hTeq : (T : ℝ) = (4 * (m : ℝ) ^ 2) ^ 2 := by
      dsimp [T]; push_cast; ring
    rw [hTeq, Real.sqrt_sq (by positivity)]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_le : 1 + Real.log (T : ℝ) ≤ (16 * (d : ℝ) + 25) * (r : ℝ) := by
    have hTle : (T : ℝ) ≤ ((2 * (r : ℝ)) ^ (8 * d + 12)) := by
      have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
      have hTeq : (T : ℝ) = 16 * ((r : ℝ) ^ (8 * d + 8)) := by
        dsimp [T, m]; push_cast; rw [← pow_mul]; congr 1; congr 1; ring
      rw [hTeq, mul_pow]
      have hpow2 : (16 : ℝ) ≤ (2 : ℝ) ^ (8 * d + 12) := by
        calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (2 : ℝ) ^ (8 * d + 12) := by
            exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hpowr : (r : ℝ) ^ (8 * d + 8) ≤ (r : ℝ) ^ (8 * d + 12) := by
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
        exact pow_le_pow_right₀ hr1 (by omega)
      exact mul_le_mul hpow2 hpowr (by positivity) (by positivity)
    have hlog1 : Real.log (T : ℝ) ≤ Real.log ((2 * (r : ℝ)) ^ (8 * d + 12)) :=
      Real.log_le_log (Nat.cast_pos.mpr hTpos) hTle
    rw [Real.log_pow] at hlog1
    have hlog2r : Real.log (2 * (r : ℝ)) ≤ 2 * (r : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (r : ℝ) by positivity)]
    have hlog2 : Real.log (T : ℝ) ≤ ((8 * d + 12 : ℕ) : ℝ) * (2 * (r : ℝ)) :=
      le_trans hlog1 (mul_le_mul_of_nonneg_left hlog2r (Nat.cast_nonneg _))
    push_cast at hlog2
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    nlinarith
  have hlog_nonneg : 0 ≤ 1 + Real.log (T : ℝ) := by
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hTpos
    linarith [Real.log_nonneg hT1]
  have hpow_le : (1 + Real.log (T : ℝ)) ^ d ≤ ((16 * (d : ℝ) + 25) * (r : ℝ)) ^ d :=
    pow_le_pow_left₀ hlog_nonneg hlog_le d
  have hchain : 2 * (m : ℝ) ^ 3 ≤ K * 1 * (4 * (m : ℝ) ^ 2) * (((16 * (d : ℝ) + 25) * (r : ℝ)) ^ d) := by
    calc 2 * (m : ℝ) ^ 3
        ≤ excess (badData T) 1 T := hlow
      _ ≤ K * 1 * Real.sqrt (T : ℝ) * (1 + Real.log (T : ℝ)) ^ d := hup
      _ = K * 1 * (4 * (m : ℝ) ^ 2) * (1 + Real.log (T : ℝ)) ^ d := by rw [hsqrt]
      _ ≤ K * 1 * (4 * (m : ℝ) ^ 2) * (((16 * (d : ℝ) + 25) * (r : ℝ)) ^ d) := by
          apply mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hm_le : (m : ℝ) ≤ Cconst * (r : ℝ) ^ d := by
    have hm2_pos : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by positivity
    rw [mul_pow] at hchain
    have hmul : (2 * (m : ℝ) ^ 2) * (m : ℝ) ≤ (2 * (m : ℝ) ^ 2) * (Cconst * (r : ℝ) ^ d) := by
      dsimp [Cconst]
      linarith
    exact le_of_mul_le_mul_left hmul hm2_pos
  have hm_ge : (r : ℝ) * (r : ℝ) ^ d ≤ (m : ℝ) := by
    have hmeq : (m : ℝ) = (r : ℝ) ^ (2 * d + 2) := by dsimp [m]; push_cast; rfl
    rw [hmeq, ← pow_succ']
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    exact pow_le_pow_right₀ hr1 (by omega)
  have hr_le : (r : ℝ) ≤ Cconst := by
    have hrd_pos : (0 : ℝ) < (r : ℝ) ^ d := by positivity
    exact le_of_mul_le_mul_right (le_trans hm_ge hm_le) hrd_pos
  linarith

end OMA.S_mo_476612_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476612.main) := OMA.S_mo_476612_Proof.disproof
