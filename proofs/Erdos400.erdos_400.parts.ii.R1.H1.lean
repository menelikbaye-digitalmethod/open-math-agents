import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1

-- Credit: @Oceanswave
/-! Hardy–Ramanujan window-truncation and log-replacement bridge (`Erdos400.erdos_400.parts.ii.R1.H1`). -/

open Filter Finset
open scoped Topology Classical

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_ii_R1.H1 := by
  intro h2 k hk
  obtain ⟨c, hc⟩ := h2 k hk
  refine ⟨c, fun ε hε => ?_⟩
  have hhalf : Tendsto (fun x : ℕ =>
      (((Icc 1 x).filter (fun n =>
        |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| ≤ (ε / 2) * Real.log (n : ℝ))).card : ℝ) / (x : ℝ))
      atTop (𝓝 1) := hc (ε / 2) (by linarith)
  have hlog_tendsto : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun x : ℕ => (1 : ℝ) / Real.log (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_tendsto
  have hloglog_div : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp hlog_tendsto
  let M : ℝ := |c| + 1
  have hMpos : 0 < M := by positivity
  have hev_log : ∀ᶠ x : ℕ in atTop, 2 ≤ Real.log (x : ℝ) :=
    (tendsto_atTop.mp hlog_tendsto) 2
  have hev_small : ∀ᶠ x : ℕ in atTop,
      Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) ≤ (ε / 2) / M := by
    have hball := (Metric.tendsto_atTop.mp hloglog_div) ((ε / 2) / M) (by positivity)
    obtain ⟨X, hX⟩ := hball
    filter_upwards [eventually_ge_atTop X, hev_log] with x hx hlog2
    have hd := hX x hx
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have hlower_lim : Tendsto (fun x : ℕ =>
      (((Icc 1 x).filter (fun n =>
        |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| ≤ (ε / 2) * Real.log (n : ℝ))).card : ℝ) / (x : ℝ) -
      (1 : ℝ) / Real.log (x : ℝ)) atTop (𝓝 1) := by
    simpa [sub_zero] using hhalf.sub hinv_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 10, hev_log, hev_small] with x hx hlog2 hsm
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hlogpos : 0 < Real.log (x : ℝ) := by linarith
    let m : ℕ := ⌊(x : ℝ) / Real.log (x : ℝ)⌋₊
    let Gn : Finset ℕ := (Icc 1 x).filter (fun n =>
      |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| ≤ (ε / 2) * Real.log (n : ℝ))
    let Gx : Finset ℕ := (Icc 1 x).filter (fun n =>
      |(Erdos400.g k n : ℝ) - c * Real.log (x : ℝ)| ≤ ε * Real.log (x : ℝ))
    have hsub : Gn \ Icc 1 m ⊆ Gx := by
      intro n hn
      obtain ⟨hnGn, hnotm⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hnIcc, hgn⟩ := Finset.mem_filter.mp hnGn
      obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hnIcc
      refine Finset.mem_filter.mpr ⟨hnIcc, ?_⟩
      have hngt : m < n := by
        by_contra hle; push Not at hle
        exact hnotm (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
      have hdiv_lt : (x : ℝ) / Real.log (x : ℝ) < (n : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hngt)
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log hnpos (by exact_mod_cast hnx)
      have hlog_diff_nonneg : 0 ≤ Real.log (x : ℝ) - Real.log (n : ℝ) := by linarith
      have hlog_diff_le : Real.log (x : ℝ) - Real.log (n : ℝ) ≤ Real.log (Real.log (x : ℝ)) := by
        have h1 : Real.log ((x : ℝ) / Real.log (x : ℝ)) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (div_pos hxpos hlogpos) hdiv_lt.le
        rw [Real.log_div hxpos.ne' hlogpos.ne'] at h1
        linarith
      have hdiff_bound : |c| * (Real.log (x : ℝ) - Real.log (n : ℝ)) ≤ (ε / 2) * Real.log (x : ℝ) := by
        have hsm' : Real.log (Real.log (x : ℝ)) ≤ ((ε / 2) / M) * Real.log (x : ℝ) :=
          (div_le_iff₀ hlogpos).mp hsm
        have hMc : |c| ≤ M := by dsimp only [M]; linarith
        have h1 : |c| * (Real.log (x : ℝ) - Real.log (n : ℝ)) ≤
            M * (((ε / 2) / M) * Real.log (x : ℝ)) :=
          mul_le_mul hMc (hlog_diff_le.trans hsm') hlog_diff_nonneg hMpos.le
        have h2' : M * (((ε / 2) / M) * Real.log (x : ℝ)) = (ε / 2) * Real.log (x : ℝ) := by
          field_simp [hMpos.ne']
        linarith
      have htri : |(Erdos400.g k n : ℝ) - c * Real.log (x : ℝ)| ≤
          |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| +
            |c * (Real.log (n : ℝ) - Real.log (x : ℝ))| := by
        have heq : (Erdos400.g k n : ℝ) - c * Real.log (x : ℝ) =
            ((Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)) +
              c * (Real.log (n : ℝ) - Real.log (x : ℝ)) := by ring
        rw [heq]
        exact abs_add_le _ _
      have habs_mul : |c * (Real.log (n : ℝ) - Real.log (x : ℝ))| =
          |c| * (Real.log (x : ℝ) - Real.log (n : ℝ)) := by
        rw [abs_mul, abs_sub_comm, abs_of_nonneg hlog_diff_nonneg]
      have hgn' : |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| ≤ (ε / 2) * Real.log (x : ℝ) :=
        hgn.trans (mul_le_mul_of_nonneg_left hlogn_le (by linarith))
      linarith
    have hcard_le : Gn.card ≤ Gx.card + m := by
      have h1 : Gn.card - (Icc 1 m).card ≤ (Gn \ Icc 1 m).card := Finset.le_card_sdiff (Icc 1 m) Gn
      have h2' : (Gn \ Icc 1 m).card ≤ Gx.card := Finset.card_le_card hsub
      have h3 : (Icc 1 m).card = m := by rw [Nat.card_Icc]; omega
      omega
    have hm_le : (m : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) :=
      Nat.floor_le (div_nonneg hxpos.le hlogpos.le)
    have hcardR : (Gn.card : ℝ) ≤ (Gx.card : ℝ) + (x : ℝ) / Real.log (x : ℝ) := by
      have h1 : (Gn.card : ℝ) ≤ (Gx.card : ℝ) + (m : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hdiv_step : (Gn.card : ℝ) / (x : ℝ) - (1 : ℝ) / Real.log (x : ℝ) ≤ (Gx.card : ℝ) / (x : ℝ) := by
      rw [sub_le_iff_le_add]
      have hrhs : (Gx.card : ℝ) / (x : ℝ) + (1 : ℝ) / Real.log (x : ℝ) =
          ((Gx.card : ℝ) + (x : ℝ) / Real.log (x : ℝ)) / (x : ℝ) := by
        field_simp [hxpos.ne', hlogpos.ne']
      rw [hrhs]
      exact div_le_div_of_nonneg_right hcardR hxpos.le
    exact hdiv_step
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    rw [div_le_one hxpos]
    have hle : ((Icc 1 x).filter (fun n =>
        |(Erdos400.g k n : ℝ) - c * Real.log (x : ℝ)| ≤ ε * Real.log (x : ℝ))).card ≤ (Icc 1 x).card :=
      Finset.card_filter_le _ _
    have hcard : (Icc 1 x).card = x := by rw [Nat.card_Icc]; omega
    exact_mod_cast (hle.trans_eq hcard)
