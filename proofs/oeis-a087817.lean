import OMAStatements.S_oeis_a087817

open Filter OMA.S_oeis_a087817

private theorem powerDominates {s t : ℝ} (hst : s < t) (k : ℝ) :
    ∀ᶠ n : ℕ in atTop, k * (n : ℝ) ^ s ≤ (n : ℝ) ^ t := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (t - s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hst)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop k, eventually_gt_atTop (0 : ℕ)] with n hk hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    k * (n : ℝ) ^ s ≤ (n : ℝ) ^ (t - s) * (n : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hpos.le _)
    _ = (n : ℝ) ^ t := by rw [← Real.rpow_add hpos, sub_add_cancel]

private theorem halfPowerBound {x c : ℝ} (hx : 0 < x) (hc : 1 / 2 ≤ c) :
    (11 / 10 : ℝ) * (x / 2) ^ c ≤ (4 / 5) * x ^ c := by
  have hhalf : (1 / 2 : ℝ) ^ c ≤ 8 / 11 := by
    calc
      (1 / 2 : ℝ) ^ c ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc
      _ ≤ 8 / 11 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
        norm_num
  rw [show x / 2 = x * (1 / 2) by ring, Real.mul_rpow hx.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hx.le c)
  linarith

set_option maxHeartbeats 1200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087817.main) := by
  rintro ⟨a, ha, c, hc₁, hc₂, ht⟩
  let l : ℝ := 2 / 3
  let u : ℝ := 17 / 25
  let e : ℝ := 8 / 25
  have hcpos : 0 < c := by linarith
  have hlc : l < c := by dsimp [l]; linarith
  have hcu : c < u := by dsimp [u]; linarith
  have henv : ∀ᶠ n : ℕ in atTop,
      (9 / 10 : ℝ) * (n : ℝ) ^ c ≤ a n ∧ (a n : ℝ) ≤ (11 / 10) * (n : ℝ) ^ c := by
    filter_upwards [(tendsto_order.1 ht).1 (9 / 10) (by norm_num),
      (tendsto_order.1 ht).2 (11 / 10) (by norm_num), eventually_gt_atTop (0 : ℕ)] with n hn hm hpos
    have hx : (0 : ℝ) < n := by exact_mod_cast hpos
    have hp := Real.rpow_pos_of_pos hx c
    exact ⟨((lt_div_iff₀ hp).mp hn).le, ((div_lt_iff₀ hp).mp hm).le⟩
  have hpower : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ l ≤ a n ∧ (a n : ℝ) ≤ (n : ℝ) ^ u := by
    filter_upwards [henv, powerDominates hlc (10 / 9), powerDominates hcu (11 / 10)] with n hv h₁ h₂
    exact ⟨by linarith [hv.1], hv.2.trans h₂⟩
  have halt : Tendsto a atTop atTop := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ l) atTop atTop :=
      (tendsto_rpow_atTop (show 0 < l by norm_num [l])).comp tendsto_natCast_atTop_atTop
    apply tendsto_atTop.2
    intro N
    filter_upwards [hpow.eventually_ge_atTop (N : ℝ), hpower] with n h₁ h₂
    exact_mod_cast h₁.trans h₂.1
  have hinc : ∀ᶠ n : ℕ in atTop, (a (a (a n)) : ℝ) ≤ (n : ℝ) ^ e := by
    filter_upwards [hpower, halt.eventually hpower, (halt.comp halt).eventually hpower,
      eventually_ge_atTop (1 : ℕ)] with n h₀ h₁ h₂ hn
    have hu : 0 ≤ u := by norm_num [u]
    have hx : (0 : ℝ) ≤ n := by positivity
    have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc
      (a (a (a n)) : ℝ) ≤ (a (a n) : ℝ) ^ u := h₂.2
      _ ≤ ((a n : ℝ) ^ u) ^ u := Real.rpow_le_rpow (by positivity) h₁.2 hu
      _ ≤ (((n : ℝ) ^ u) ^ u) ^ u :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_le_rpow (by positivity) h₀.2 hu) hu
      _ = (n : ℝ) ^ (u * u * u) := by
        rw [← Real.rpow_mul (Real.rpow_nonneg hx _), ← Real.rpow_mul hx]
        ring_nf
      _ ≤ (n : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [u, e])
  obtain ⟨M, hM⟩ := eventually_atTop.1 (henv.and (hpower.and hinc))
  have hallow : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ u ≤ N / 4 := by
    filter_upwards [powerDominates (show u < 1 by norm_num [u]) 4] with N h
    rw [Real.rpow_one] at h
    linarith
  have hscale : e - l + 1 < c := by norm_num [e, l]; linarith
  obtain ⟨N, hN, hcut, hsmall⟩ :
      ∃ N : ℕ, 4 * (M + 1) ≤ N ∧ (N : ℝ) ^ u ≤ N / 4 ∧
        41 * (N : ℝ) ^ (e - l + 1) ≤ (N : ℝ) ^ c := by
    exact (show ∀ᶠ N : ℕ in atTop, _ from
      (eventually_ge_atTop (4 * (M + 1))).and (hallow.and (powerDominates hscale 41))).exists
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let cost : ℝ := 4 * (N : ℝ) ^ (e - l)
  have hcost : 0 < cost := by dsimp [cost]; positivity
  have hcostN : cost * N = 4 * (N : ℝ) ^ (e - l + 1) := by
    rw [Real.rpow_add hNpos, Real.rpow_one]
    unfold cost
    ring
  have hall (m : ℕ) (hlo : (N : ℝ) / 4 ≤ m) (hhi : m ≤ N) :
      (a m : ℝ) ≤ (4 / 5) * (N : ℝ) ^ c + cost * m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hmge : M ≤ m := by
        have hcast : (4 * (M + 1) : ℝ) ≤ N := by exact_mod_cast hN
        by_contra! h
        have h' : (m : ℝ) < M := by exact_mod_cast h
        linarith
      by_cases hm : (m : ℝ) ≤ (N : ℝ) / 2
      · have h₁ := (hM m hmge).1.2
        have h₂ := Real.rpow_le_rpow (show (0 : ℝ) ≤ m by positivity) hm hcpos.le
        have h₃ := halfPowerBound hNpos (by linarith : 1 / 2 ≤ c)
        have h₄ : 0 ≤ cost * (m : ℝ) := by positivity
        linarith
      · have hm' : (N : ℝ) / 4 ≤ ((m - 1 : ℕ) : ℝ) := by
          have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
          have hmpos : 1 ≤ m := by
            have hr : (1 : ℝ) ≤ m := by linarith
            exact_mod_cast hr
          rw [Nat.cast_sub hmpos, Nat.cast_one]
          linarith
        have hm1 : M ≤ m - 1 := by
          have hcast : (4 * (M + 1) : ℝ) ≤ N := by exact_mod_cast hN
          by_contra! h
          have h' : ((m - 1 : ℕ) : ℝ) < M := by exact_mod_cast h
          linarith
        let d := a (m - 1)
        have hdm : (d : ℝ) ≤ (N : ℝ) / 4 :=
          (hM _ hm1).2.1.2.trans ((Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast (show m - 1 ≤ N by omega)) (by norm_num [u])).trans hcut)
        have hdlo : (N : ℝ) ^ l / 4 ≤ d := by
          have h₁ := Real.rpow_le_rpow (show (0 : ℝ) ≤ N / 4 by positivity) hm' (show 0 ≤ l by norm_num [l])
          rw [Real.div_rpow hNpos.le (by norm_num : (0 : ℝ) ≤ 4)] at h₁
          have h₄ : (4 : ℝ) ^ l ≤ 4 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
              (by norm_num [l] : l ≤ 1)
          have h₂ := div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le l)
            (Real.rpow_pos_of_pos (by norm_num) l) h₄
          exact h₂.trans (h₁.trans (hM _ hm1).2.1.1)
        have hdpos : 0 < d := by
          have h : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hdlo
          exact_mod_cast h
        have hdle : d ≤ m := by
          have hr : (d : ℝ) ≤ m := by linarith
          exact_mod_cast hr
        have hsub : ((m - d : ℕ) : ℝ) = (m : ℝ) - d := Nat.cast_sub hdle
        have hi := ih (m - d) (by omega) (by rw [hsub]; linarith) (by omega)
        have hdelta : (a (a (a (m - 1))) : ℝ) ≤ (N : ℝ) ^ e :=
          (hM _ hm1).2.2.trans (Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast (show m - 1 ≤ N by omega)) (by norm_num [e]))
        have hpay : (N : ℝ) ^ e ≤ cost * d := by
          calc
            (N : ℝ) ^ e = cost * ((N : ℝ) ^ l / 4) := by
              unfold cost
              rw [show (4 * (N : ℝ) ^ (e - l)) * ((N : ℝ) ^ l / 4) =
                (N : ℝ) ^ (e - l) * (N : ℝ) ^ l by ring, ← Real.rpow_add hNpos, sub_add_cancel]
            _ ≤ cost * d := mul_le_mul_of_nonneg_left hdlo hcost.le
        have hrec : (a m : ℝ) = (a (a (a (m - 1))) : ℝ) + a (m - d) := by
          have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
          have h3 : (2 : ℝ) < m := by linarith
          have h3' : 2 < m := by exact_mod_cast h3
          exact_mod_cast ha.2.2 m (by omega : 3 ≤ m)
        rw [hsub] at hi
        linarith [mul_sub cost (m : ℝ) (d : ℝ)]
  have hf := hall N (by linarith) le_rfl
  have hnlo := (hM N (by omega)).1.1
  have hcp := Real.rpow_pos_of_pos hNpos c
  nlinarith [hsmall]
