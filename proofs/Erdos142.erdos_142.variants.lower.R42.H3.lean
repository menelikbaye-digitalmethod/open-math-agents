import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42
open Asymptotics Erdos142 Filter Real
open scoped Topology
private lemma card_two_le_one : ∀ N : ℕ, r 2 N ≤ 1 := by
  intro N
  apply csSup_le'
  rintro _ ⟨S, _, hf, rfl⟩
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have no {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : False :=
    (by decide : ¬(2 : ℕ∞) ≤ 1) (hf _ (Set.pair_subset hx hy) (Nat.isAPOfLength_pair h))
  exact le_antisymm (le_of_not_gt (no hb ha)) (le_of_not_gt (no ha hb))
private lemma one_isLittleO : (fun _ : ℕ => (1 : ℝ)) =o[atTop]
    (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ)) := by
  have hlog : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hquot : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlog.tendsto_div_nhds_zero
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hquot.eventually (eventually_lt_nhds hc), eventually_ge_atTop 2]
    with n hn hn2
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast this
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hden : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hnpos hlogpos
  have hbound : Real.log (n : ℝ) < c * (n : ℝ) := by
    have := (div_lt_iff₀ hnpos).mp hn
    linarith
  have h1 : 1 < c * ‖(n : ℝ) / Real.log (n : ℝ)‖ := by
    rw [Real.norm_eq_abs, abs_of_pos hden]
    have h2 : (1 : ℝ) < c * (n : ℝ) / Real.log (n : ℝ) :=
      (lt_div_iff₀ hlogpos).mpr (by simpa using hbound)
    calc (1 : ℝ) < c * (n : ℝ) / Real.log (n : ℝ) := h2
      _ = c * ((n : ℝ) / Real.log (n : ℝ)) := by ring
  simpa using le_of_lt h1
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42.H3 := by
  have hBigO : (fun N : ℕ => (r 2 N : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards with N
    have h := card_two_le_one N
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r 2 N : ℝ))]
    have : (r 2 N : ℝ) ≤ 1 := by exact_mod_cast h
    simpa using this
  exact hBigO.trans_isLittleO one_isLittleO
