import OMAStatements.S_arxiv_2603_18243

open Filter OMA.S_arxiv_2603_18243
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2603_18243.main) := by
  classical
  intro h
  have h10 : 9 / 10 ≤ Real.log 10 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10⁻¹)
    rw [Real.log_inv] at this; linarith
  have h10p : 0 < Real.log 10 := by linarith
  have h4 : Real.log 10000 ≤ 36 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    rw [show (10000 : ℝ) = 10 ^ 4 by norm_num, Real.log_pow]; norm_num; linarith
  have hp (k b : ℕ) (h1 : 10 ^ 8 * 10 ^ k < b) (h2 : b ≤ 10 ^ 8 * 10 ^ k + 10 ^ k + 1) : persistent 10000 b := by
    set t : ℝ := 10 ^ k
    set B : ℝ := 10 ^ 8 * t
    set q : ℝ := b / B
    set r := Real.log q / Real.log 10
    have hB : 0 < B := by positivity
    have h1' : B < b := by dsimp [B, t]; exact_mod_cast h1
    have h2' : (b : ℝ) ≤ B + t + 1 := by dsimp [B, t]; exact_mod_cast h2
    have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
    have hq1 : 1 < q := (lt_div_iff₀ hB).2 (by linarith)
    have hq2 : q ≤ 1 + 1 / 50000000 := (div_le_iff₀ hB).2 (by dsimp [B]; linarith)
    have hr0 : 0 < r := div_pos (Real.log_pos hq1) h10p
    have hr1 : r ≤ 1 / 1000000 := (div_le_iff₀ h10p).2 (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < q)])
    have hlog : Real.logb 10 b = (k + 8 : ℕ) + r := by
      have e := Real.logb_div (b := 10) (hB.trans h1').ne' hB.ne'
      have eB : Real.logb 10 B = (k + 8 : ℕ) := by
        rw [show B = 10 ^ (k + 8) by dsimp [B, t]; rw [pow_add]; ring, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one]
      change r = _ at e; linarith
    have hfl : ⌊Real.logb 10 b⌋ = (k + 8 : ℕ) := Int.floor_eq_iff.2 ⟨by rw [hlog]; push_cast; linarith, by rw [hlog]; push_cast; linarith⟩
    have hfr : Int.fract (Real.logb 10 b) = r := by rw [Int.fract, hfl, hlog]; push_cast; ring
    have hd : (1000000 : ℕ) ≤ digit (Real.logb 10 b) 1 := by
      refine Nat.le_floor ?_; simp only [completeQuotient, hfr]
      rw [← one_div, le_div_iff₀ hr0]; push_cast; linarith
    refine ⟨0, fun j hj => by rw [Nat.le_zero.1 hj]; simpa [completeQuotient, hfr] using hr0.ne',
      by simp [denominatorPair], ?_⟩
    simp only [denominatorPair, mul_one, Nat.cast_ofNat]
    have : (1000000 : ℝ) ≤ digit (Real.logb 10 b) 1 := by exact_mod_cast hd
    linarith
  let L (k : ℕ) := 10 ^ 8 * 10 ^ k
  let R (k : ℕ) := L k + 10 ^ k
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun k =>
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) k)).trans (Nat.le_mul_of_pos_left _ (by decide))) tendsto_id
  have hR : Tendsto R atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hL
  have ht := ((tendsto_const_nhds (x := (100000001 : ℝ))).mul (h.comp hR)).sub
    ((tendsto_const_nhds (x := (100000000 : ℝ))).mul (h.comp hL))
  have hc : ∀ k, (100000001 : ℝ) * (blockCount (persistent 10000) (R k) / R k) -
      100000000 * (blockCount (persistent 10000) (L k) / L k) = 1 := fun k => by
    have hb : blockCount (persistent 10000) (R k) = blockCount (persistent 10000) (L k) + 10 ^ k := by
      unfold blockCount; rw [Finset.sum_range_add]; congr 1
      calc _ = ∑ _ ∈ Finset.range (10 ^ k), 1 := Finset.sum_congr rfl fun i hi =>
            if_pos (hp k _ (by dsimp [L]; omega) (by have := Finset.mem_range.1 hi; dsimp [L]; omega))
        _ = _ := by simp
    have : (0 : ℝ) < 10 ^ k := by positivity
    have eR : (R k : ℝ) = 100000001 * 10 ^ k := by dsimp [R, L]; push_cast; ring
    have eL : (L k : ℝ) = 100000000 * 10 ^ k := by dsimp [L]; push_cast; ring
    rw [hb, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, eR, eL]; field_simp; ring
  have he := tendsto_nhds_unique (ht.congr hc) tendsto_const_nhds
  norm_num at he
