import OMAStatements.S_mo_328019

namespace MO328019Proof

open OMA.S_mo_328019 Filter Finset

private lemma multipliable_cos_div_pow {d : ℕ} (hd : 3 ≤ d) (C : ℝ) :
    Multipliable (fun k : ℕ => Real.cos (C / (d : ℝ) ^ (k + 1))) := by
  have hgeo : Summable (fun k : ℕ => (C ^ 2 / (2 * (d : ℝ) ^ 2)) * ((1 / (d : ℝ) ^ 2) ^ k)) := by
    refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
    rw [div_lt_one (by positivity)]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hsum : Summable (fun k : ℕ => ‖Real.cos (C / (d : ℝ) ^ (k + 1)) - 1‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeo
    have h1 : 1 - (C / (d : ℝ) ^ (k + 1)) ^ 2 / 2 ≤ Real.cos (C / (d : ℝ) ^ (k + 1)) :=
      Real.one_sub_sq_div_two_le_cos
    have h2 : Real.cos (C / (d : ℝ) ^ (k + 1)) ≤ 1 := Real.cos_le_one _
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h2)]
    have hpow : (C / (d : ℝ) ^ (k + 1)) ^ 2 / 2 =
        (C ^ 2 / (2 * (d : ℝ) ^ 2)) * ((1 / (d : ℝ) ^ 2) ^ k) := by
      rw [pow_succ']
      ring
    linarith
  exact (multipliable_one_add_of_summable hsum).congr fun k => by ring

private lemma cantorFourier_multipliable {d : ℕ} (hd : 3 ≤ d) (n : ℤ) :
    Multipliable (fun k : ℕ => Real.cos (Real.pi * (n : ℝ) / (d : ℝ) ^ (k + 1))) := by
  simpa [mul_div_assoc] using multipliable_cos_div_pow hd (Real.pi * (n : ℝ))

private lemma cantorFourier_neg {d : ℕ} (n : ℤ) :
    cantorFourier d (-n) = cantorFourier d n := by
  unfold cantorFourier
  congr 1
  ext k
  have h : Real.pi * ((-n : ℤ) : ℝ) / (d : ℝ) ^ (k + 1) =
      -(Real.pi * (n : ℝ) / (d : ℝ) ^ (k + 1)) := by push_cast; ring
  rw [h, Real.cos_neg]

private lemma cantorFourier_natAbs {d : ℕ} (n : ℤ) :
    cantorFourier d n = cantorFourier d (n.natAbs : ℤ) := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
  · conv_lhs => rw [h, cantorFourier_neg]

private lemma tailCosProd_pos {d : ℕ} (hd : 3 ≤ d) : 0 < tailCosProd d := by
  unfold tailCosProd
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let f : ℕ → ℝ := fun ℓ => Real.cos (Real.pi / (d : ℝ) ^ (ℓ + 1))
  have hf_pos : ∀ ℓ : ℕ, 0 < f ℓ := fun ℓ => by
    apply Real.cos_pos_of_mem_Ioo
    have hdp : (3 : ℝ) ≤ (d : ℝ) ^ (ℓ + 1) := by
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
        _ ≤ (3 : ℝ) ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos ℓ)
        _ ≤ (d : ℝ) ^ (ℓ + 1) := pow_le_pow_left₀ (by norm_num) hd3 _
    have hdiv_pos : 0 < Real.pi / (d : ℝ) ^ (ℓ + 1) := div_pos Real.pi_pos (by positivity)
    have hdiv_lt : Real.pi / (d : ℝ) ^ (ℓ + 1) < Real.pi / 2 := by
      rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
      linarith
    exact ⟨by linarith, hdiv_lt⟩
  have hf_ge_half : ∀ ℓ : ℕ, 1 / 2 ≤ f ℓ := fun ℓ => by
    have hdp : (3 : ℝ) ≤ (d : ℝ) ^ (ℓ + 1) := by
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
        _ ≤ (3 : ℝ) ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos ℓ)
        _ ≤ (d : ℝ) ^ (ℓ + 1) := pow_le_pow_left₀ (by norm_num) hd3 _
    have hle : Real.pi / (d : ℝ) ^ (ℓ + 1) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hdp
    calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos (Real.pi / (d : ℝ) ^ (ℓ + 1)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by positivity))
          (by linarith [Real.pi_pos]) hle
  have hf_le_one : ∀ ℓ : ℕ, f ℓ ≤ 1 := fun ℓ => Real.cos_le_one _
  have hlog_sum : Summable (fun ℓ : ℕ => Real.log (f ℓ)) := by
    rw [← summable_neg_iff]
    have hgeo : Summable (fun ℓ : ℕ => (Real.pi ^ 2 / (d : ℝ) ^ 2) * ((1 / (d : ℝ) ^ 2) ^ ℓ)) := by
      refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
      rw [div_lt_one (by positivity)]
      nlinarith
    refine Summable.of_nonneg_of_le (fun ℓ => ?_) (fun ℓ => ?_) hgeo
    · exact neg_nonneg.mpr (Real.log_nonpos (hf_pos ℓ).le (hf_le_one ℓ))
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (hf_pos ℓ))
      rw [Real.log_inv] at hlog
      have h1 : -Real.log (f ℓ) ≤ (1 - f ℓ) / f ℓ := by
        have heq : (f ℓ)⁻¹ - 1 = (1 - f ℓ) / f ℓ := by
          have hne : f ℓ ≠ 0 := (hf_pos ℓ).ne'
          field_simp
        linarith
      have h2 : (1 - f ℓ) / f ℓ ≤ 2 * (1 - f ℓ) := by
        rw [div_le_iff₀ (hf_pos ℓ)]
        have h1f : 0 ≤ 1 - f ℓ := sub_nonneg.mpr (hf_le_one ℓ)
        nlinarith [hf_ge_half ℓ]
      have h3 : 1 - f ℓ ≤ (Real.pi / (d : ℝ) ^ (ℓ + 1)) ^ 2 / 2 := by
        have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / (d : ℝ) ^ (ℓ + 1))
        linarith
      have h4 : (Real.pi / (d : ℝ) ^ (ℓ + 1)) ^ 2 =
          (Real.pi ^ 2 / (d : ℝ) ^ 2) * ((1 / (d : ℝ) ^ 2) ^ ℓ) := by
        rw [pow_succ']
        ring
      linarith
  have hexp_lim :
      Tendsto (fun N : ℕ => ∏ ℓ ∈ range N, f ℓ) atTop
        (nhds (Real.exp (∑' ℓ : ℕ, Real.log (f ℓ)))) := by
    have ht := (Real.continuous_exp.tendsto _).comp hlog_sum.hasSum.tendsto_sum_nat
    refine ht.congr fun N => ?_
    simp only [Function.comp_def, Real.exp_sum]
    refine Finset.prod_congr rfl fun ℓ _ => Real.exp_log (hf_pos ℓ)
  have hmul_lim : Tendsto (fun N : ℕ => ∏ ℓ ∈ range N, f ℓ) atTop (nhds (∏' ℓ : ℕ, f ℓ)) :=
    (multipliable_cos_div_pow hd Real.pi).tendsto_prod_tprod_nat
  rw [tendsto_nhds_unique hmul_lim hexp_lim]
  exact Real.exp_pos _

private lemma abs_cos_le_cos_of_mem_Icc {a δ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2)
    (ha1 : δ ≤ a) (ha2 : a ≤ Real.pi - δ) : |Real.cos a| ≤ Real.cos δ := by
  by_cases ha : a ≤ Real.pi / 2
  · have hcos_nonneg : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha⟩
    rw [abs_of_nonneg hcos_nonneg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos]) ha1
  · have hpi2 : Real.pi / 2 ≤ a := le_of_not_ge ha
    have hcos_nonpos : Real.cos a ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hpi2 (by linarith)
    rw [abs_of_nonpos hcos_nonpos, ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos]) (by linarith)

private lemma mod_mul_div_self (m a b : ℕ) (ha : 0 < a) :
    (m % (a * b)) / a = (m / a) % b := by
  by_cases hb : b = 0
  · subst hb; simp
  have hab : 0 < a * b := Nat.mul_pos ha (Nat.pos_of_ne_zero hb)
  have h1 : m = (a * b) * (m / (a * b)) + m % (a * b) := (Nat.div_add_mod m (a * b)).symm
  have h2 : m / a = b * (m / (a * b)) + (m % (a * b)) / a := by
    calc m / a = (a * (b * (m / (a * b))) + m % (a * b)) / a := by
          rw [← mul_assoc]; exact congrArg (· / a) h1
      _ = b * (m / (a * b)) + (m % (a * b)) / a := by rw [Nat.mul_add_div ha]
  have hlt : (m % (a * b)) / a < b := Nat.div_lt_of_lt_mul (Nat.mod_lt m hab)
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma digit_lt {d : ℕ} (hd : 0 < d) (m j : ℕ) : digit d m j < d :=
  Nat.mod_lt _ hd

private lemma digit_eq_mod_div (d m j : ℕ) (hd : 0 < d) :
    digit d m j = (m % d ^ (j + 1)) / d ^ j := by
  unfold digit
  rw [pow_succ, mod_mul_div_self m (d ^ j) d (pow_pos hd j)]

private lemma mod_pow_succ_eq (d m j : ℕ) (hd : 0 < d) :
    m % d ^ (j + 1) = digit d m j * d ^ j + m % d ^ j := by
  rw [digit_eq_mod_div d m j hd]
  have hmod : (m % d ^ (j + 1)) % d ^ j = m % d ^ j := by
    rw [pow_succ]
    exact Nat.mod_mod_of_dvd m (dvd_mul_right (d ^ j) d)
  have h := (Nat.div_add_mod (m % d ^ (j + 1)) (d ^ j)).symm
  rw [hmod, mul_comm] at h
  exact h

private lemma abs_cos_cantor_term_eq (d m j : ℕ) (hd : 0 < d) :
    |Real.cos (Real.pi * (m : ℝ) / (d : ℝ) ^ (j + 1))| =
      |Real.cos (Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1))| := by
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ (j + 1) := by positivity
  have hdecomp : m = d ^ (j + 1) * (m / d ^ (j + 1)) + m % d ^ (j + 1) :=
    (Nat.div_add_mod m (d ^ (j + 1))).symm
  have hsplit : Real.pi * (m : ℝ) / (d : ℝ) ^ (j + 1) =
      Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) +
        (((m / d ^ (j + 1) : ℕ) : ℤ) : ℝ) * Real.pi := by
    have hm : (m : ℝ) = (d : ℝ) ^ (j + 1) * ((m / d ^ (j + 1) : ℕ) : ℝ) +
        ((m % d ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hdecomp
    rw [hm, Int.cast_natCast]
    field_simp
    ring
  rw [hsplit, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma abs_cos_bad_pos_le {d m j : ℕ} (hd : 3 ≤ d)
    (hj : (digit d m j ≠ 0 ∧ digit d m j ≠ d - 1) ∨ (0 < j ∧ digit d m j ≠ digit d m (j - 1))) :
    |Real.cos (Real.pi * (m : ℝ) / (d : ℝ) ^ (j + 1))| ≤ Real.cos (Real.pi / (d : ℝ) ^ 2) := by
  have hd0 : 0 < d := by omega
  rw [abs_cos_cantor_term_eq d m j hd0]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hδ0 : 0 ≤ Real.pi / (d : ℝ) ^ 2 := by positivity
  have hδpi : Real.pi / (d : ℝ) ^ 2 ≤ Real.pi / 2 := by
    rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
    nlinarith
  apply abs_cos_le_cos_of_mem_Icc hδ0 hδpi
  · have hnat_lo : d ^ (j + 1) ≤ (m % d ^ (j + 1)) * d ^ 2 := by
      rcases j with _ | j'
      · have h0 : digit d m 0 ≠ 0 := by
          rcases hj with ⟨h0, _⟩ | ⟨hjpos, _⟩
          · exact h0
          · omega
        have hdig : 1 ≤ m % d := by
          have hpos : 0 < m % d := by simpa [digit] using Nat.pos_of_ne_zero h0
          omega
        calc d ^ (0 + 1) = d := pow_one d
          _ ≤ 1 * d ^ 2 := by nlinarith
          _ ≤ (m % d ^ (0 + 1)) * d ^ 2 := by
            simpa [pow_one] using Nat.mul_le_mul_right (d ^ 2) hdig
      · have hr : d ^ j' ≤ m % d ^ (j' + 2) := by
          rcases hj with ⟨h0, _⟩ | ⟨_, hne⟩
          · have hdig : 1 ≤ digit d m (j' + 1) := Nat.pos_of_ne_zero h0
            have h1 : d ^ (j' + 1) ≤ digit d m (j' + 1) * d ^ (j' + 1) := Nat.le_mul_of_pos_left _ hdig
            have h2 : digit d m (j' + 1) * d ^ (j' + 1) ≤ m % d ^ (j' + 2) := by
              rw [mod_pow_succ_eq d m (j' + 1) hd0]; exact Nat.le_add_right _ _
            have h3 : d ^ j' ≤ d ^ (j' + 1) := Nat.pow_le_pow_right hd0 (Nat.le_succ j')
            exact h3.trans (h1.trans h2)
          · by_cases h0 : digit d m (j' + 1) = 0
            · have hdig : 1 ≤ digit d m j' := by
                have hne' : digit d m (j' + 1) ≠ digit d m j' := by simpa using hne
                omega
              have h1 : d ^ j' ≤ digit d m j' * d ^ j' := Nat.le_mul_of_pos_left _ hdig
              have h2 : digit d m j' * d ^ j' ≤ m % d ^ (j' + 1) := by
                rw [mod_pow_succ_eq d m j' hd0]; exact Nat.le_add_right _ _
              have h3 : m % d ^ (j' + 1) ≤ m % d ^ (j' + 2) := by
                rw [mod_pow_succ_eq d m (j' + 1) hd0]; exact Nat.le_add_left _ _
              exact h1.trans (h2.trans h3)
            · have hdig : 1 ≤ digit d m (j' + 1) := Nat.pos_of_ne_zero h0
              have h1 : d ^ (j' + 1) ≤ digit d m (j' + 1) * d ^ (j' + 1) := Nat.le_mul_of_pos_left _ hdig
              have h2 : digit d m (j' + 1) * d ^ (j' + 1) ≤ m % d ^ (j' + 2) := by
                rw [mod_pow_succ_eq d m (j' + 1) hd0]; exact Nat.le_add_right _ _
              have h3 : d ^ j' ≤ d ^ (j' + 1) := Nat.pow_le_pow_right hd0 (Nat.le_succ j')
              exact h3.trans (h1.trans h2)
        calc d ^ (j' + 1 + 1) = d ^ j' * d ^ 2 := by ring
          _ ≤ (m % d ^ (j' + 2)) * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) hr
    have hR : (d : ℝ) ^ (j + 1) ≤ ((m % d ^ (j + 1) : ℕ) : ℝ) * (d : ℝ) ^ 2 := by
      exact_mod_cast hnat_lo
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  · have hnat_hi : d ^ (j + 1) ≤ (d ^ (j + 1) - m % d ^ (j + 1)) * d ^ 2 := by
      rcases j with _ | j'
      · have hne : digit d m 0 ≠ d - 1 := by
          rcases hj with ⟨_, h1⟩ | ⟨hjpos, _⟩
          · exact h1
          · omega
        have hlt : digit d m 0 < d := digit_lt hd0 m 0
        have hle : m % d ≤ d - 2 := by
          have : digit d m 0 ≤ d - 2 := by omega
          simpa [digit] using this
        have hsub : 2 ≤ d - m % d := by omega
        calc d ^ (0 + 1) = d := pow_one d
          _ ≤ 2 * d ^ 2 := by nlinarith
          _ ≤ (d ^ (0 + 1) - m % d ^ (0 + 1)) * d ^ 2 := by
            simpa [pow_one] using Nat.mul_le_mul_right (d ^ 2) hsub
      · have hrem : d ^ j' ≤ d ^ (j' + 2) - m % d ^ (j' + 2) := by
          rcases hj with ⟨_, h1⟩ | ⟨_, hne⟩
          · have hlt : digit d m (j' + 1) < d := digit_lt hd0 m (j' + 1)
            have hle : digit d m (j' + 1) ≤ d - 2 := by omega
            have hm1 : m % d ^ (j' + 1) < d ^ (j' + 1) := Nat.mod_lt _ (pow_pos hd0 _)
            have hbound : m % d ^ (j' + 2) + d ^ (j' + 1) ≤ d ^ (j' + 2) := by
              rw [mod_pow_succ_eq d m (j' + 1) hd0]
              have hmul : digit d m (j' + 1) * d ^ (j' + 1) ≤ (d - 2) * d ^ (j' + 1) :=
                Nat.mul_le_mul_right _ hle
              have hsub2 : (d - 2) * d ^ (j' + 1) + 2 * d ^ (j' + 1) = d * d ^ (j' + 1) := by
                rw [← Nat.add_mul]; congr 1; omega
              calc digit d m (j' + 1) * d ^ (j' + 1) + m % d ^ (j' + 1) + d ^ (j' + 1)
                  ≤ (d - 2) * d ^ (j' + 1) + d ^ (j' + 1) + d ^ (j' + 1) := by omega
                _ = (d - 2) * d ^ (j' + 1) + 2 * d ^ (j' + 1) := by ring
                _ = d ^ (j' + 2) := by rw [hsub2]; ring
            have h3 : d ^ j' ≤ d ^ (j' + 1) := Nat.pow_le_pow_right hd0 (Nat.le_succ j')
            omega
          · by_cases h1 : digit d m (j' + 1) = d - 1
            · have hlt_prev : digit d m j' < d := digit_lt hd0 m j'
              have hle_prev : digit d m j' ≤ d - 2 := by
                have hne' : digit d m (j' + 1) ≠ digit d m j' := by simpa using hne
                omega
              have hm0 : m % d ^ j' < d ^ j' := Nat.mod_lt _ (pow_pos hd0 _)
              have hbound : m % d ^ (j' + 2) + d ^ j' ≤ d ^ (j' + 2) := by
                rw [mod_pow_succ_eq d m (j' + 1) hd0, h1, mod_pow_succ_eq d m j' hd0]
                have hmul : digit d m j' * d ^ j' ≤ (d - 2) * d ^ j' :=
                  Nat.mul_le_mul_right _ hle_prev
                have hsub1 : (d - 1) * d ^ (j' + 1) + d ^ (j' + 1) = d ^ (j' + 2) := by
                  calc (d - 1) * d ^ (j' + 1) + d ^ (j' + 1)
                      = (d - 1 + 1) * d ^ (j' + 1) := by ring
                    _ = d * d ^ (j' + 1) := by congr 1; omega
                    _ = d ^ (j' + 2) := by ring
                have hsub2 : (d - 2) * d ^ j' + 2 * d ^ j' = d ^ (j' + 1) := by
                  calc (d - 2) * d ^ j' + 2 * d ^ j'
                      = (d - 2 + 2) * d ^ j' := by ring
                    _ = d * d ^ j' := by congr 1; omega
                    _ = d ^ (j' + 1) := by ring
                omega
              omega
            · have hlt : digit d m (j' + 1) < d := digit_lt hd0 m (j' + 1)
              have hle : digit d m (j' + 1) ≤ d - 2 := by omega
              have hm1 : m % d ^ (j' + 1) < d ^ (j' + 1) := Nat.mod_lt _ (pow_pos hd0 _)
              have hbound : m % d ^ (j' + 2) + d ^ (j' + 1) ≤ d ^ (j' + 2) := by
                rw [mod_pow_succ_eq d m (j' + 1) hd0]
                have hmul : digit d m (j' + 1) * d ^ (j' + 1) ≤ (d - 2) * d ^ (j' + 1) :=
                  Nat.mul_le_mul_right _ hle
                have hsub2 : (d - 2) * d ^ (j' + 1) + 2 * d ^ (j' + 1) = d ^ (j' + 2) := by
                  calc (d - 2) * d ^ (j' + 1) + 2 * d ^ (j' + 1)
                      = (d - 2 + 2) * d ^ (j' + 1) := by ring
                    _ = d * d ^ (j' + 1) := by congr 1; omega
                    _ = d ^ (j' + 2) := by ring
                omega
              have h3 : d ^ j' ≤ d ^ (j' + 1) := Nat.pow_le_pow_right hd0 (Nat.le_succ j')
              omega
        calc d ^ (j' + 1 + 1) = d ^ j' * d ^ 2 := by ring
          _ ≤ (d ^ (j' + 2) - m % d ^ (j' + 2)) * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) hrem
    have hlt_rem : m % d ^ (j + 1) ≤ d ^ (j + 1) := (Nat.mod_lt _ (pow_pos hd0 _)).le
    have hR : (d : ℝ) ^ (j + 1) ≤ ((d : ℝ) ^ (j + 1) - ((m % d ^ (j + 1) : ℕ) : ℝ)) * (d : ℝ) ^ 2 := by
      have hcast : ((d ^ (j + 1) : ℕ) : ℝ) ≤
          (((d ^ (j + 1) - m % d ^ (j + 1) : ℕ) : ℝ)) * ((d : ℝ) ^ 2) := by
        exact_mod_cast hnat_hi
      rwa [Nat.cast_sub hlt_rem, Nat.cast_pow] at hcast
    rw [le_sub_iff_add_le]
    have hdiv : ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) + 1 / (d : ℝ) ^ 2 ≤ 1 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
      linarith
    calc Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) + Real.pi / (d : ℝ) ^ 2
        = Real.pi * (((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) + 1 / (d : ℝ) ^ 2) := by ring
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hdiv Real.pi_pos.le
      _ = Real.pi := mul_one _

private lemma abs_cantorFourier_le_badPosCount {d : ℕ} (hd : 3 ≤ d) (n : ℤ) :
    |cantorFourier d n| ≤ (Real.cos (Real.pi / (d : ℝ) ^ 2)) ^ badPosCount d n.natAbs := by
  rw [cantorFourier_natAbs]
  set m := n.natAbs
  let f : ℕ → ℝ := fun j => Real.cos (Real.pi * (m : ℝ) / (d : ℝ) ^ (j + 1))
  let S : Finset ℕ := (Finset.range (m + 1)).filter fun j =>
    (digit d m j ≠ 0 ∧ digit d m j ≠ d - 1) ∨ (0 < j ∧ digit d m j ≠ digit d m (j - 1))
  have hS_card : S.card = badPosCount d m := rfl
  have hprod_le : ∀ N : ℕ, m + 1 ≤ N →
      |∏ j ∈ Finset.range N, f j| ≤ (Real.cos (Real.pi / (d : ℝ) ^ 2)) ^ badPosCount d m := by
    intro N hN
    rw [Finset.abs_prod]
    have hS_sub : S ⊆ Finset.range N :=
      (Finset.filter_subset _ _).trans (Finset.range_mono hN)
    rw [← Finset.prod_sdiff hS_sub]
    have h1 : ∏ j ∈ Finset.range N \ S, |f j| ≤ 1 :=
      Finset.prod_le_one (fun j _ => abs_nonneg _) (fun j _ => Real.abs_cos_le_one _)
    have h2 : ∏ j ∈ S, |f j| ≤ (Real.cos (Real.pi / (d : ℝ) ^ 2)) ^ S.card := by
      calc ∏ j ∈ S, |f j|
          ≤ ∏ _j ∈ S, Real.cos (Real.pi / (d : ℝ) ^ 2) := by
            refine Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j hj => ?_)
            exact abs_cos_bad_pos_le hd (Finset.mem_filter.mp hj).2
        _ = (Real.cos (Real.pi / (d : ℝ) ^ 2)) ^ S.card := Finset.prod_const _
    calc (∏ j ∈ Finset.range N \ S, |f j|) * ∏ j ∈ S, |f j|
        ≤ 1 * (Real.cos (Real.pi / (d : ℝ) ^ 2)) ^ S.card :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun j _ => abs_nonneg _) zero_le_one
      _ = (Real.cos (Real.pi / (d : ℝ) ^ 2)) ^ badPosCount d m := by rw [one_mul, hS_card]
  have hlim : Tendsto (fun N : ℕ => |∏ j ∈ Finset.range N, f j|) atTop (nhds |cantorFourier d m|) :=
    (continuous_abs.tendsto _).comp (cantorFourier_multipliable hd m).tendsto_prod_tprod_nat
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨m + 1, hprod_le⟩)

private lemma cos_pi_div_sq_pos_lt_one {d : ℕ} (hd : 3 ≤ d) :
    0 < Real.cos (Real.pi / (d : ℝ) ^ 2) ∧ Real.cos (Real.pi / (d : ℝ) ^ 2) < 1 := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  constructor
  · apply Real.cos_pos_of_mem_Ioo
    have h1 : 0 < Real.pi / (d : ℝ) ^ 2 := by positivity
    have h2 : Real.pi / (d : ℝ) ^ 2 < Real.pi / 2 := by
      rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
      nlinarith
    exact ⟨by linarith, h2⟩
  · rw [← Real.cos_zero]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    exact le_mul_of_one_le_right Real.pi_pos.le h1

private lemma exists_badPosCount_bound {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ K : ℕ, ∀ n ∈ largeFourierSet d ε, badPosCount d n.natAbs ≤ K := by
  set c := Real.cos (Real.pi / (d : ℝ) ^ 2)
  obtain ⟨hc0, hc1⟩ := cos_pi_div_sq_pos_lt_one hd
  have hpow : Tendsto (fun k : ℕ => c ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1
  obtain ⟨K, hK⟩ := (hpow.eventually (gt_mem_nhds hε0)).exists
  refine ⟨K, fun n hn => ?_⟩
  by_contra hgt
  have hle : K ≤ badPosCount d n.natAbs := Nat.le_of_not_ge hgt
  have h1 : |cantorFourier d n| ≤ c ^ badPosCount d n.natAbs :=
    abs_cantorFourier_le_badPosCount hd n
  have h2 : c ^ badPosCount d n.natAbs ≤ c ^ K := pow_le_pow_of_le_one hc0.le hc1.le hle
  have hmem : ε < |cantorFourier d n| := hn
  linarith

private def runStart (d m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if digit d m (j + 1) = digit d m j then runStart d m j else j + 1

private lemma runStart_le (d m j : ℕ) : runStart d m j ≤ j := by
  induction j with
  | zero => simp [runStart]
  | succ j ih =>
    simp only [runStart]
    split_ifs
    · exact ih.trans (Nat.le_succ j)
    · exact le_rfl

private lemma runStart_is_zero_or_trans (d m j : ℕ) :
    runStart d m j = 0 ∨
      (0 < runStart d m j ∧ digit d m (runStart d m j) ≠ digit d m (runStart d m j - 1)) := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    simp only [runStart]
    split_ifs with heq
    · exact ih
    · right; exact ⟨Nat.succ_pos j, heq⟩

private lemma three_pow_gt (m : ℕ) : m < 3 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    calc m + 1 < 3 ^ m + 1 := by omega
      _ ≤ 3 ^ m * 3 := by omega
      _ = 3 ^ (m + 1) := (pow_succ 3 m).symm

private lemma digit_zero_of_le {d m j : ℕ} (hd : 3 ≤ d) (hm : m ≤ j) : digit d m j = 0 := by
  unfold digit
  have hpow : m < d ^ j := (three_pow_gt m).trans_le
    ((Nat.pow_le_pow_right (by norm_num) hm).trans (Nat.pow_le_pow_left hd j))
  rw [Nat.div_eq_of_lt hpow, Nat.zero_mod]

private lemma runStart_le_m {d m j : ℕ} (hd : 3 ≤ d) : runStart d m j ≤ m := by
  induction j with
  | zero => simp [runStart]
  | succ j ih =>
    by_cases hmj : m ≤ j
    · simp only [runStart, digit_zero_of_le hd hmj, digit_zero_of_le hd (hmj.trans (Nat.le_succ j)),
        ↓reduceIte]
      exact ih
    · exact (runStart_le d m (j + 1)).trans (by omega)

private lemma mod_pow_of_runStart_zero {d m j : ℕ} (hd : 0 < d) (hz : digit d m j = 0) :
    m % d ^ (j + 1) = m % d ^ runStart d m j := by
  induction j with
  | zero =>
    have h0 : m % d ^ 1 = 0 := by simpa [digit] using hz
    simp only [runStart, pow_zero, Nat.mod_one]
    exact h0
  | succ j ih =>
    simp only [runStart]
    split_ifs with heq
    · rw [mod_pow_succ_eq d m (j + 1) hd, hz, zero_mul, zero_add]
      exact ih (heq.symm.trans hz)
    · rw [mod_pow_succ_eq d m (j + 1) hd, hz, zero_mul, zero_add]

private lemma mod_pow_of_runStart_pred {d m j : ℕ} (hd : 0 < d) (hp : digit d m j = d - 1) :
    m % d ^ (j + 1) + d ^ runStart d m j = d ^ (j + 1) + m % d ^ runStart d m j := by
  induction j with
  | zero =>
    simp only [runStart, pow_zero, Nat.mod_one, add_zero]
    have hmod : m % d ^ 1 = d - 1 := by simpa [digit] using hp
    rw [hmod]
    rw [pow_one]
    omega
  | succ j ih =>
    simp only [runStart]
    split_ifs with heq
    · have ih' := ih (heq.symm.trans hp)
      rw [mod_pow_succ_eq d m (j + 1) hd, hp]
      have hpow : (d - 1) * d ^ (j + 1) + d ^ (j + 1) = d ^ (j + 1 + 1) := by
        calc (d - 1) * d ^ (j + 1) + d ^ (j + 1) = (d - 1 + 1) * d ^ (j + 1) := by ring
          _ = d * d ^ (j + 1) := by congr 1; omega
          _ = d ^ (j + 1 + 1) := by ring
      omega
    · rw [mod_pow_succ_eq d m (j + 1) hd, hp]
      have hpow : (d - 1) * d ^ (j + 1) + d ^ (j + 1) = d ^ (j + 1 + 1) := by
        calc (d - 1) * d ^ (j + 1) + d ^ (j + 1) = (d - 1 + 1) * d ^ (j + 1) := by ring
          _ = d * d ^ (j + 1) := by congr 1; omega
          _ = d ^ (j + 1 + 1) := by ring
      omega

private lemma cos_le_abs_cos_of_extremal {d m j : ℕ} (hd : 3 ≤ d)
    (hext : onlyExtremalDigits d m) :
    Real.cos (Real.pi / (d : ℝ) ^ (j - runStart d m j + 1)) ≤
      |Real.cos (Real.pi * (m : ℝ) / (d : ℝ) ^ (j + 1))| := by
  have hd0 : 0 < d := by omega
  rw [abs_cos_cantor_term_eq d m j hd0]
  set s := runStart d m j
  have hs_le : s ≤ j := runStart_le d m j
  have hpow_eq : (d : ℝ) ^ (j + 1) = (d : ℝ) ^ s * (d : ℝ) ^ (j - s + 1) := by
    rw [← pow_add]; congr 1; omega
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpi_le : Real.pi / (d : ℝ) ^ (j - s + 1) ≤ Real.pi / 2 := by
    rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
    have h1 : (3 : ℝ) ≤ (d : ℝ) ^ (j - s + 1) := by
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
        _ ≤ (3 : ℝ) ^ (j - s + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos _)
        _ ≤ (d : ℝ) ^ (j - s + 1) := pow_le_pow_left₀ (by norm_num) hd3 _
    linarith
  rcases hext j with hz | hp
  · have hmod := mod_pow_of_runStart_zero hd0 hz
    have hlt : m % d ^ (j + 1) < d ^ s := by
      rw [hmod]
      exact Nat.mod_lt _ (pow_pos hd0 s)
    have hltR : ((m % d ^ (j + 1) : ℕ) : ℝ) ≤ (d : ℝ) ^ s := by exact_mod_cast hlt.le
    have hpos_pow : (0 : ℝ) < (d : ℝ) ^ (j - s + 1) := by positivity
    have ha_le : Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) ≤
        Real.pi / (d : ℝ) ^ (j - s + 1) := by
      rw [hpow_eq, div_le_div_iff₀ (by positivity) hpos_pow]
      calc Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) * (d : ℝ) ^ (j - s + 1)
          ≤ Real.pi * (d : ℝ) ^ s * (d : ℝ) ^ (j - s + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hltR Real.pi_pos.le) hpos_pow.le
        _ = Real.pi * ((d : ℝ) ^ s * (d : ℝ) ^ (j - s + 1)) := by ring
    have hcos_nonneg : 0 ≤ Real.cos (Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1)) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) by positivity],
         ha_le.trans hpi_le⟩
    rw [abs_of_nonneg hcos_nonneg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (hpi_le.trans (by linarith [Real.pi_pos])) ha_le
  · have hmod := mod_pow_of_runStart_pred hd0 hp
    have hlt_rem : m % d ^ (j + 1) ≤ d ^ (j + 1) := (Nat.mod_lt _ (pow_pos hd0 _)).le
    have hrem : d ^ (j + 1) - m % d ^ (j + 1) ≤ d ^ s :=
      Nat.sub_le_of_le_add (by
        have h1 : d ^ (j + 1) ≤ d ^ (j + 1) + m % d ^ runStart d m j := Nat.le_add_right _ _
        rw [← hmod] at h1
        exact h1.trans_eq (Nat.add_comm _ _))
    have hremR : (d : ℝ) ^ (j + 1) - ((m % d ^ (j + 1) : ℕ) : ℝ) ≤ (d : ℝ) ^ s := by
      have hcast : ((d ^ (j + 1) - m % d ^ (j + 1) : ℕ) : ℝ) ≤ (d : ℝ) ^ s := by exact_mod_cast hrem
      rwa [Nat.cast_sub hlt_rem, Nat.cast_pow] at hcast
    have hpos_pow : (0 : ℝ) < (d : ℝ) ^ (j - s + 1) := by positivity
    have ha_ge : Real.pi - Real.pi / (d : ℝ) ^ (j - s + 1) ≤
        Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) := by
      have h1 : Real.pi * ((d : ℝ) ^ (j + 1) - ((m % d ^ (j + 1) : ℕ) : ℝ)) / (d : ℝ) ^ (j + 1) ≤
          Real.pi / (d : ℝ) ^ (j - s + 1) := by
        rw [hpow_eq, div_le_div_iff₀ (by positivity) hpos_pow]
        calc Real.pi * ((d : ℝ) ^ s * (d : ℝ) ^ (j - s + 1) - ((m % d ^ (j + 1) : ℕ) : ℝ)) *
                (d : ℝ) ^ (j - s + 1)
            = Real.pi * ((d : ℝ) ^ (j + 1) - ((m % d ^ (j + 1) : ℕ) : ℝ)) * (d : ℝ) ^ (j - s + 1) := by
              rw [hpow_eq]
          _ ≤ Real.pi * (d : ℝ) ^ s * (d : ℝ) ^ (j - s + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hremR Real.pi_pos.le) hpos_pow.le
          _ = Real.pi * ((d : ℝ) ^ s * (d : ℝ) ^ (j - s + 1)) := by ring
      have h2 : Real.pi * ((d : ℝ) ^ (j + 1) - ((m % d ^ (j + 1) : ℕ) : ℝ)) / (d : ℝ) ^ (j + 1) =
          Real.pi - Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) := by
        have : (d : ℝ) ^ (j + 1) ≠ 0 := by positivity
        field_simp
      linarith
    have ha_le : Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have : ((m % d ^ (j + 1) : ℕ) : ℝ) ≤ (d : ℝ) ^ (j + 1) := by exact_mod_cast hlt_rem
      nlinarith [Real.pi_pos]
    have hcos_nonpos : Real.cos (Real.pi * ((m % d ^ (j + 1) : ℕ) : ℝ) / (d : ℝ) ^ (j + 1)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    rw [abs_of_nonpos hcos_nonpos, ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr ha_le)
      (hpi_le.trans (by linarith [Real.pi_pos])) (by linarith)

private lemma tailCosProd_pow_le_abs_cantorFourier {d : ℕ} (hd : 3 ≤ d) (n : ℤ)
    (hext : onlyExtremalDigits d n.natAbs) :
    (tailCosProd d) ^ (transCount d n.natAbs + 1) ≤ |cantorFourier d n| := by
  rw [cantorFourier_natAbs]
  set m := n.natAbs
  let f : ℕ → ℝ := fun j => Real.cos (Real.pi * (m : ℝ) / (d : ℝ) ^ (j + 1))
  let g : ℕ → ℝ := fun ℓ => Real.cos (Real.pi / (d : ℝ) ^ (ℓ + 1))
  let T : Finset ℕ := (Finset.range (m + 1)).filter fun j =>
    0 < j ∧ digit d m j ≠ digit d m (j - 1)
  let T₀ : Finset ℕ := insert 0 T
  have hT0_card : T₀.card = transCount d m + 1 := by
    have h0 : 0 ∉ T := by simp [T]
    rw [Finset.card_insert_of_notMem h0]
    rfl
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hg_pos : ∀ ℓ : ℕ, 0 < g ℓ := fun ℓ => by
    apply Real.cos_pos_of_mem_Ioo
    have hdp : (3 : ℝ) ≤ (d : ℝ) ^ (ℓ + 1) := by
      calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
        _ ≤ (3 : ℝ) ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos ℓ)
        _ ≤ (d : ℝ) ^ (ℓ + 1) := pow_le_pow_left₀ (by norm_num) hd3 _
    have hdiv_lt : Real.pi / (d : ℝ) ^ (ℓ + 1) < Real.pi / 2 := by
      rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
      linarith
    exact ⟨by linarith [div_pos Real.pi_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ (ℓ + 1))], hdiv_lt⟩
  have hg_le_one : ∀ ℓ : ℕ, g ℓ ≤ 1 := fun ℓ => Real.cos_le_one _
  have hprod_ge : ∀ N : ℕ,
      (∏ ℓ ∈ Finset.range N, g ℓ) ^ (transCount d m + 1) ≤ |∏ j ∈ Finset.range N, f j| := by
    intro N
    rw [Finset.abs_prod, ← hT0_card]
    let φ : ℕ → ℕ × ℕ := fun j => (runStart d m j, j - runStart d m j)
    have hφ_inj : Set.InjOn φ (Finset.range N) := by
      intro j₁ _ j₂ _ h
      have h1 : (φ j₁).1 + (φ j₁).2 = (φ j₂).1 + (φ j₂).2 := by
        have ha := congrArg Prod.fst h
        have hb := congrArg Prod.snd h
        dsimp [φ] at *
        omega
      have hle1 := runStart_le d m j₁
      have hle2 := runStart_le d m j₂
      dsimp [φ] at h1
      omega
    have hφ_maps : ∀ j ∈ Finset.range N, φ j ∈ T₀ ×ˢ Finset.range N := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨?_, by dsimp [φ]; omega⟩
      rcases runStart_is_zero_or_trans d m j with h0 | ⟨hpos, hne⟩
      · simp [φ, T₀, h0]
      · simp only [φ, T₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, T]
        right
        exact ⟨Nat.lt_succ_of_le (runStart_le_m hd), hpos, hne⟩
    have hsub : (Finset.range N).image φ ⊆ T₀ ×ˢ Finset.range N :=
      Finset.image_subset_iff.mpr hφ_maps
    have hbox : (∏ ℓ ∈ Finset.range N, g ℓ) ^ T₀.card =
        ∏ p ∈ T₀ ×ˢ Finset.range N, g p.2 := by
      rw [Finset.prod_product]
      simp only [Finset.prod_const]
    rw [hbox, ← Finset.prod_sdiff hsub]
    have htail_le : ∏ p ∈ (T₀ ×ˢ Finset.range N) \ (Finset.range N).image φ, g p.2 ≤ 1 :=
      Finset.prod_le_one (fun p _ => (hg_pos p.2).le) (fun p _ => hg_le_one p.2)
    have himg : ∏ p ∈ (Finset.range N).image φ, g p.2 =
        ∏ j ∈ Finset.range N, g (j - runStart d m j) :=
      Finset.prod_image fun x hx y hy hxy => hφ_inj hx hy hxy
    have hle_prod : ∏ j ∈ Finset.range N, g (j - runStart d m j) ≤ ∏ j ∈ Finset.range N, |f j| :=
      Finset.prod_le_prod (fun j _ => (hg_pos _).le)
        (fun j _ => cos_le_abs_cos_of_extremal hd hext)
    calc (∏ p ∈ (T₀ ×ˢ Finset.range N) \ (Finset.range N).image φ, g p.2) *
            ∏ p ∈ (Finset.range N).image φ, g p.2
        ≤ 1 * ∏ j ∈ Finset.range N, g (j - runStart d m j) := by
          rw [himg]
          exact mul_le_mul htail_le le_rfl (Finset.prod_nonneg fun j _ => (hg_pos _).le) zero_le_one
      _ ≤ ∏ j ∈ Finset.range N, |f j| := by rw [one_mul]; exact hle_prod
  have hlim_lhs : Tendsto (fun N : ℕ => (∏ ℓ ∈ Finset.range N, g ℓ) ^ (transCount d m + 1)) atTop
      (nhds ((tailCosProd d) ^ (transCount d m + 1))) :=
    ((multipliable_cos_div_pow hd Real.pi).tendsto_prod_tprod_nat).pow _
  have hlim_rhs : Tendsto (fun N : ℕ => |∏ j ∈ Finset.range N, f j|) atTop
      (nhds |cantorFourier d m|) :=
    (continuous_abs.tendsto _).comp (cantorFourier_multipliable hd m).tendsto_prod_tprod_nat
  exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hprod_ge

private lemma abs_cantorFourier_pow_base {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    |cantorFourier d (d ^ k : ℤ)| = tailCosProd d := by
  let f : ℕ → ℝ := fun j => Real.cos (Real.pi * ((d ^ k : ℤ) : ℝ) / (d : ℝ) ^ (j + 1))
  have hmul : Multipliable (fun j : ℕ => f (j + k)) := by
    refine (multipliable_cos_div_pow hd Real.pi).congr fun j => ?_
    dsimp [f]
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [Int.cast_pow, Int.cast_natCast, show j + k + 1 = k + (j + 1) by omega, pow_add]
    field_simp
    ring
  have hsplit := hmul.prod_mul_tprod_nat_mul'
  change (∏ j ∈ Finset.range k, f j) * ∏' j : ℕ, f (j + k) = cantorFourier d (d ^ k : ℤ) at hsplit
  have hpre : |∏ j ∈ Finset.range k, f j| = 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun j hj => ?_
    rw [Finset.mem_range] at hj
    dsimp [f]
    have hpow : ((d ^ k : ℕ) : ℝ) / (d : ℝ) ^ (j + 1) = ((d ^ (k - (j + 1)) : ℤ) : ℝ) := by
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hk : k = (j + 1) + (k - (j + 1)) := by omega
      conv_lhs => rw [hk]
      push_cast
      rw [pow_add]
      field_simp
    rw [Int.cast_pow, Int.cast_natCast, mul_div_assoc]
    have hpow' : (d : ℝ) ^ k / (d : ℝ) ^ (j + 1) = ((d ^ (k - (j + 1)) : ℤ) : ℝ) := by
      simpa using hpow
    rw [hpow', mul_comm Real.pi _, Real.cos_int_mul_pi, abs_zpow, abs_neg, abs_one, one_zpow]
  have htail : ∏' j : ℕ, f (j + k) = tailCosProd d := by
    unfold tailCosProd
    congr 1
    ext j
    dsimp [f]
    congr 1
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    rw [Int.cast_pow, Int.cast_natCast, show j + k + 1 = k + (j + 1) by omega, pow_add]
    field_simp
  rw [← hsplit, abs_mul, hpre, one_mul, htail, abs_of_pos (tailCosProd_pos hd)]

private lemma largeFourierSet_infinite {d : ℕ} (hd : 3 ≤ d) {ε : ℝ}
    (hε : ε < tailCosProd d) : (largeFourierSet d ε).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((d ^ k : ℕ) : ℤ)) ?_ ?_
  · intro a b hab
    have hnat : d ^ a = d ^ b := Int.ofNat.inj hab
    exact Nat.pow_right_injective (by omega) hnat
  · intro k
    change ε < |cantorFourier d (d ^ k : ℤ)|
    rw [abs_cantorFourier_pow_base hd k]
    exact hε

private def nonExtremalCount (d M K : ℕ) : ℕ :=
  ((Finset.range (d ^ M)).filter fun m =>
    ((Finset.range M).filter fun j => digit d m j ≠ 0 ∧ digit d m j ≠ d - 1).card ≤ K).card

private lemma digit_mul_add {d q c j : ℕ} (hc : c < d) :
    digit d (q * d + c) (j + 1) = digit d q j := by
  unfold digit
  rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_comm q d, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hc, add_zero]

private lemma digit_mul_add_zero {d q c : ℕ} (hc : c < d) :
    digit d (q * d + c) 0 = c := by
  unfold digit
  simp only [pow_zero, Nat.div_one]
  rw [mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private lemma nonExtremalCount_le {d : ℕ} (hd : 3 ≤ d) (M K : ℕ) :
    nonExtremalCount d M K ≤ d ^ K * (M + 1) ^ K * 2 ^ M := by
  induction M generalizing K with
  | zero =>
    unfold nonExtremalCount
    have hle : ((Finset.range (d ^ 0)).filter fun m =>
        ((Finset.range 0).filter fun j => digit d m j ≠ 0 ∧ digit d m j ≠ d - 1).card ≤ K).card ≤
        (Finset.range 1).card := by
      rw [pow_zero]
      exact Finset.card_filter_le (Finset.range 1) _
    simp only [Finset.card_range] at hle
    have h1 : 1 ≤ d ^ K * (0 + 1) ^ K * 2 ^ 0 := by
      have hk : 1 ≤ d ^ K := Nat.one_le_pow _ _ (by omega)
      simpa using hk
    exact hle.trans h1
  | succ M ih =>
    have hd0 : 0 < d := by omega
    let bad : ℕ → ℕ → ℕ := fun m N =>
      ((Finset.range N).filter fun j => digit d m j ≠ 0 ∧ digit d m j ≠ d - 1).card
    have hbad_step : ∀ q c : ℕ, c < d →
        bad (q * d + c) (M + 1) =
          (if c ≠ 0 ∧ c ≠ d - 1 then 1 else 0) + bad q M := by
      intro q c hc
      dsimp [bad]
      by_cases hcb : c ≠ 0 ∧ c ≠ d - 1
      · rw [if_pos hcb]
        have hset : (Finset.range (M + 1)).filter
            (fun j => digit d (q * d + c) j ≠ 0 ∧ digit d (q * d + c) j ≠ d - 1) =
            insert 0 (((Finset.range M).filter fun j =>
              digit d q j ≠ 0 ∧ digit d q j ≠ d - 1).image Nat.succ) := by
          ext j
          rcases j with _ | j
          · simp [digit_mul_add_zero hc, hcb]
          · simp [digit_mul_add hc]
        rw [hset, Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ Nat.succ_injective]
        ring
      · rw [if_neg hcb, zero_add]
        have hset : (Finset.range (M + 1)).filter
            (fun j => digit d (q * d + c) j ≠ 0 ∧ digit d (q * d + c) j ≠ d - 1) =
            ((Finset.range M).filter fun j =>
              digit d q j ≠ 0 ∧ digit d q j ≠ d - 1).image Nat.succ := by
          ext j
          rcases j with _ | j
          · simp [digit_mul_add_zero hc, hcb]
          · simp [digit_mul_add hc]
        rw [hset, Finset.card_image_of_injective _ Nat.succ_injective]
    let S := (Finset.range (d ^ (M + 1))).filter (fun m => bad m (M + 1) ≤ K)
    let A₁ := (Finset.range (d ^ M)).filter (fun q => bad q M ≤ K)
    let A₂ := (Finset.range (d ^ M)).filter (fun q => bad q M ≤ K - 1)
    let step : ℕ × ℕ → ℕ := fun p => p.1 * d + p.2
    let C₁ : Finset ℕ := {0, d - 1}
    let C₂ : Finset ℕ := (Finset.range d).filter (fun c => c ≠ 0 ∧ c ≠ d - 1)
    have hS_sub : S ⊆ (A₁ ×ˢ C₁).image step ∪ (if K = 0 then ∅ else (A₂ ×ˢ C₂).image step) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      rcases hm with ⟨hm_lt, hm_bad⟩
      have hq_lt : m / d < d ^ M := by
        rw [Nat.div_lt_iff_lt_mul hd0]
        simpa [pow_succ] using hm_lt
      have hc_lt : m % d < d := Nat.mod_lt m hd0
      have hm_eq : step (m / d, m % d) = m := by
        dsimp [step]
        rw [mul_comm]
        exact Nat.div_add_mod m d
      have hstep_eq := hbad_step (m / d) (m % d) hc_lt
      rw [show (m / d) * d + m % d = m by rw [mul_comm]; exact Nat.div_add_mod m d] at hstep_eq
      rw [Finset.mem_union]
      by_cases hc : m % d ≠ 0 ∧ m % d ≠ d - 1
      · right
        have hK0 : K ≠ 0 := by
          rw [hstep_eq, if_pos hc] at hm_bad
          omega
        rw [if_neg hK0, Finset.mem_image]
        refine ⟨(m / d, m % d), Finset.mem_product.mpr ⟨?_, ?_⟩, hm_eq⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨hq_lt, ?_⟩
          rw [hstep_eq, if_pos hc] at hm_bad
          dsimp only
          omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, hc⟩
      · left
        rw [Finset.mem_image]
        refine ⟨(m / d, m % d), Finset.mem_product.mpr ⟨?_, ?_⟩, hm_eq⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨hq_lt, ?_⟩
          rw [hstep_eq, if_neg hc] at hm_bad
          dsimp only
          omega
        · simp only [C₁, Finset.mem_insert, Finset.mem_singleton]
          tauto
    have hC₁_card : C₁.card ≤ 2 := Finset.card_le_two
    have hC₂_card : C₂.card ≤ d := (Finset.card_filter_le _ _).trans_eq (Finset.card_range d)
    have hcard_le : nonExtremalCount d (M + 1) K ≤
        nonExtremalCount d M K * 2 + (if K = 0 then 0 else nonExtremalCount d M (K - 1) * d) := by
      change S.card ≤ A₁.card * 2 + (if K = 0 then 0 else A₂.card * d)
      calc S.card
          ≤ ((A₁ ×ˢ C₁).image step ∪ (if K = 0 then ∅ else (A₂ ×ˢ C₂).image step)).card :=
            Finset.card_le_card hS_sub
        _ ≤ ((A₁ ×ˢ C₁).image step).card + (if K = 0 then ∅ else (A₂ ×ˢ C₂).image step).card :=
            Finset.card_union_le _ _
        _ ≤ A₁.card * C₁.card + (if K = 0 then 0 else A₂.card * C₂.card) := by
            refine Nat.add_le_add (Finset.card_image_le.trans_eq (Finset.card_product _ _)) ?_
            split_ifs
            · simp
            · exact Finset.card_image_le.trans_eq (Finset.card_product _ _)
        _ ≤ A₁.card * 2 + (if K = 0 then 0 else A₂.card * d) := by
            refine Nat.add_le_add (Nat.mul_le_mul_left _ hC₁_card) ?_
            split_ifs
            · exact le_rfl
            · exact Nat.mul_le_mul_left _ hC₂_card
    rcases K with _ | K'
    · simp only [↓reduceIte, add_zero] at hcard_le
      calc nonExtremalCount d (M + 1) 0
          ≤ nonExtremalCount d M 0 * 2 := hcard_le
        _ ≤ (d ^ 0 * (M + 1) ^ 0 * 2 ^ M) * 2 := Nat.mul_le_mul_right 2 (ih 0)
        _ = d ^ 0 * (M + 1 + 1) ^ 0 * 2 ^ (M + 1) := by ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hcard_le
      have hpow_step : (M + 1) ^ (K' + 1) + (M + 1) ^ K' ≤ (M + 1 + 1) ^ (K' + 1) := by
        have h1 : (M + 1) ^ K' ≤ (M + 1 + 1) ^ K' :=
          Nat.pow_le_pow_left (Nat.le_succ _) K'
        have h2 : (M + 1) * (M + 1) ^ K' ≤ (M + 1) * (M + 1 + 1) ^ K' :=
          Nat.mul_le_mul_left _ h1
        calc (M + 1) ^ (K' + 1) + (M + 1) ^ K'
            = (M + 1) * (M + 1) ^ K' + (M + 1) ^ K' := by rw [pow_succ']
          _ ≤ (M + 1) * (M + 1 + 1) ^ K' + (M + 1 + 1) ^ K' := Nat.add_le_add h2 h1
          _ = (M + 1 + 1) ^ (K' + 1) := by rw [pow_succ']; ring
      calc nonExtremalCount d (M + 1) (K' + 1)
          ≤ nonExtremalCount d M (K' + 1) * 2 + nonExtremalCount d M K' * d := hcard_le
        _ ≤ (d ^ (K' + 1) * (M + 1) ^ (K' + 1) * 2 ^ M) * 2 +
              (d ^ K' * (M + 1) ^ K' * 2 ^ M) * d :=
            Nat.add_le_add (Nat.mul_le_mul_right 2 (ih (K' + 1))) (Nat.mul_le_mul_right d (ih K'))
        _ = d ^ (K' + 1) * 2 ^ M * (2 * (M + 1) ^ (K' + 1) + (M + 1) ^ K') := by ring
        _ ≤ d ^ (K' + 1) * 2 ^ M * (2 * (M + 1 + 1) ^ (K' + 1)) := by
            refine Nat.mul_le_mul_left _ ?_
            omega
        _ = d ^ (K' + 1) * (M + 1 + 1) ^ (K' + 1) * 2 ^ (M + 1) := by ring

private lemma hasZeroDensity_of_badPosCount_bound {d K : ℕ} (hd : 3 ≤ d) (S : Set ℤ)
    (hS : ∀ n ∈ S, badPosCount d n.natAbs ≤ K) : hasZeroDensity S := by
  unfold hasZeroDensity
  open Classical in
  let ratio : ℕ → ℝ := fun N =>
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ S)).card : ℝ) / (2 * (N : ℝ) + 1)
  change Tendsto ratio atTop (nhds 0)
  let M : ℕ → ℕ := fun N => Nat.log d N + 1
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ratio N ≤ (d : ℝ) ^ (K + 1) * ((M N + 1 : ℕ) : ℝ) ^ K * ((2 : ℝ) / (d : ℝ)) ^ (M N) := by
    intro N hN1
    have hd1 : 1 < d := by omega
    have hN_lt : N < d ^ (M N) := Nat.lt_pow_succ_log_self hd1 N
    have hN_ge : d ^ (M N - 1) ≤ N := Nat.pow_log_le_self d (by omega)
    let A := (Finset.range (d ^ (M N))).filter fun m =>
      ((Finset.range (M N)).filter fun j => digit d m j ≠ 0 ∧ digit d m j ≠ d - 1).card ≤ K
    have hA_card : A.card = nonExtremalCount d (M N) K := rfl
    have hsub : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ S) ⊆
        A.image Int.ofNat ∪ A.image (fun m : ℕ => -(m : ℤ)) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_abs : n.natAbs ≤ N := by omega
      have hn_lt : n.natAbs < d ^ (M N) := hn_abs.trans_lt hN_lt
      have hn_bad : badPosCount d n.natAbs ≤ K := hS n hn.2
      have hdigits_le :
          ((Finset.range (M N)).filter fun j =>
            digit d n.natAbs j ≠ 0 ∧ digit d n.natAbs j ≠ d - 1).card ≤ badPosCount d n.natAbs := by
        refine Finset.card_le_card fun j hj => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
        refine ⟨?_, Or.inl hj.2⟩
        by_contra hge
        have hle : n.natAbs + 1 ≤ j := Nat.le_of_not_lt hge
        have hz : digit d n.natAbs j = 0 := digit_zero_of_le hd (by omega)
        exact hj.2.1 hz
      have hmA : n.natAbs ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, hdigits_le.trans hn_bad⟩
      rw [Finset.mem_union]
      rcases Int.natAbs_eq n with h | h
      · left; exact Finset.mem_image.mpr ⟨n.natAbs, hmA, h.symm⟩
      · right; exact Finset.mem_image.mpr ⟨n.natAbs, hmA, h.symm⟩
    have hcard_nat :
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ S)).card ≤
          2 * (d ^ K * (M N + 1) ^ K * 2 ^ (M N)) := by
      calc ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ S)).card
          ≤ (A.image Int.ofNat ∪ A.image (fun m : ℕ => -(m : ℤ))).card :=
            Finset.card_le_card hsub
        _ ≤ (A.image Int.ofNat).card + (A.image (fun m : ℕ => -(m : ℤ))).card :=
            Finset.card_union_le _ _
        _ ≤ A.card + A.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * nonExtremalCount d (M N) K := by rw [hA_card]; ring
        _ ≤ 2 * (d ^ K * (M N + 1) ^ K * 2 ^ (M N)) :=
            Nat.mul_le_mul_left 2 (nonExtremalCount_le hd (M N) K)
    have hcard_R :
        (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ S)).card : ℝ) ≤
          2 * (d : ℝ) ^ K * ((M N + 1 : ℕ) : ℝ) ^ K * (2 : ℝ) ^ (M N) := by
      have hcast :
          (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ S)).card : ℝ) ≤
            ((2 * (d ^ K * (M N + 1) ^ K * 2 ^ (M N)) : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hcast
    have hpow_M : (d : ℝ) ^ (M N) ≤ (d : ℝ) * (N : ℝ) := by
      have hnat : d ^ (M N) ≤ d * N := by
        have hMeq : M N = (M N - 1) + 1 := by simp [M]
        conv_lhs => rw [hMeq, pow_succ']
        exact Nat.mul_le_mul_left d hN_ge
      exact_mod_cast hnat
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h2N1 : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hinv : 1 / (2 * (N : ℝ) + 1) ≤ (d : ℝ) / (2 * (d : ℝ) ^ (M N)) := by
      rw [div_le_div_iff₀ h2N1 (by positivity)]
      linarith
    calc ratio N
        ≤ (2 * (d : ℝ) ^ K * ((M N + 1 : ℕ) : ℝ) ^ K * (2 : ℝ) ^ (M N)) *
            (1 / (2 * (N : ℝ) + 1)) := by
          dsimp [ratio]
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right hcard_R (by positivity)
      _ ≤ (2 * (d : ℝ) ^ K * ((M N + 1 : ℕ) : ℝ) ^ K * (2 : ℝ) ^ (M N)) *
            ((d : ℝ) / (2 * (d : ℝ) ^ (M N))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (d : ℝ) ^ (K + 1) * ((M N + 1 : ℕ) : ℝ) ^ K * ((2 : ℝ) / (d : ℝ)) ^ (M N) := by
          have hdM_ne : (d : ℝ) ^ (M N) ≠ 0 := by positivity
          rw [div_pow, pow_succ]
          field_simp
          ring
  have hM_tendsto : Tendsto M atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨d ^ B, fun N hN => ?_⟩
    have hd1 : 1 < d := by omega
    have hlog : B ≤ Nat.log d N := Nat.le_log_of_pow_le hd1 hN
    dsimp [M]
    omega
  have hg_tendsto : Tendsto
      (fun m : ℕ => (d : ℝ) ^ (K + 1) * ((m + 1 : ℕ) : ℝ) ^ K * ((2 : ℝ) / (d : ℝ)) ^ m)
      atTop (nhds 0) := by
    have hr : |(2 : ℝ) / (d : ℝ)| < 1 := by
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
      linarith
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one K hr
    have hshift : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ K * ((2 : ℝ) / (d : ℝ)) ^ (m + 1))
        atTop (nhds 0) :=
      h0.comp (tendsto_add_atTop_nat 1)
    have hmul := (tendsto_const_nhds (x := (d : ℝ) ^ (K + 1) * ((d : ℝ) / 2))).mul hshift
    rw [mul_zero] at hmul
    refine hmul.congr fun m => ?_
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hcancel : (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 := by field_simp
    rw [show (2 / (d : ℝ)) ^ (m + 1) = (2 / (d : ℝ)) ^ m * (2 / (d : ℝ)) by rw [pow_succ']; ring]
    calc (d : ℝ) ^ (K + 1) * ((d : ℝ) / 2) *
            (((m + 1 : ℕ) : ℝ) ^ K * ((2 / (d : ℝ)) ^ m * (2 / (d : ℝ))))
        = (d : ℝ) ^ (K + 1) * ((m + 1 : ℕ) : ℝ) ^ K * (2 / (d : ℝ)) ^ m *
            ((d : ℝ) / 2 * (2 / (d : ℝ))) := by ring
      _ = (d : ℝ) ^ (K + 1) * ((m + 1 : ℕ) : ℝ) ^ K * (2 / (d : ℝ)) ^ m := by
          rw [hcancel, mul_one]
  have hcomp := hg_tendsto.comp hM_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
  · exact Eventually.of_forall fun N => by dsimp [ratio]; positivity
  · exact eventually_atTop.mpr ⟨1, hbound⟩

private lemma largeFourierSet_zeroDensity {d : ℕ} (hd : 3 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) : hasZeroDensity (largeFourierSet d ε) := by
  obtain ⟨K, hK⟩ := exists_badPosCount_bound hd hε0
  exact hasZeroDensity_of_badPosCount_bound hd (largeFourierSet d ε) hK

private lemma posLiminfOn_zeroDensity {d : ℕ} (hd : 3 ≤ d) {B : Set ℤ}
    (hB : PosLiminfOn d Bᶜ) : hasZeroDensity Bᶜ := by
  open Classical in
  rcases hB with ⟨c, hc0, N₀, hN₀⟩
  let ε : ℝ := min (c / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεc : ε < c := (min_le_left _ _).trans_lt (by linarith)
  have hA := largeFourierSet_zeroDensity hd hε0
  unfold hasZeroDensity at hA ⊢
  let rA : ℕ → ℝ := fun N =>
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ largeFourierSet d ε)).card : ℝ) /
      (2 * (N : ℝ) + 1)
  let rB : ℕ → ℝ := fun N =>
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ Bᶜ)).card : ℝ) /
      (2 * (N : ℝ) + 1)
  let rTail : ℕ → ℝ := fun N => (2 * (N₀ : ℝ) + 1) / (2 * (N : ℝ) + 1)
  have hTail : Tendsto rTail atTop (nhds 0) := by
    have hden : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hden
  have hsum_tendsto : Tendsto (fun N : ℕ => rA N + rTail N) atTop (nhds (0 + 0)) := hA.add hTail
  rw [add_zero] at hsum_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto ?_ ?_
  · exact Eventually.of_forall fun N => by positivity
  · refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    have hsub : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ Bᶜ) ⊆
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ largeFourierSet d ε) ∪
          Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      rcases lt_or_ge |n| (N₀ : ℤ) with hlt | hge
      · right; rw [abs_lt] at hlt; omega
      · left
        refine ⟨hn.1, ?_⟩
        have hc_le : c ≤ |cantorFourier d n| := hN₀ n hn.2 hge
        exact hεc.trans_le hc_le
    have hcard_le :
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ Bᶜ)).card ≤
          ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ largeFourierSet d ε)).card +
            (Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hIcc_card : ((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card : ℝ) = 2 * (N₀ : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hcast : ((N₀ : ℤ) + 1 - -(N₀ : ℤ)).toNat = 2 * N₀ + 1 := by omega
      rw [hcast]
      push_cast
      ring
    have hcard_R :
        (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ Bᶜ)).card : ℝ) ≤
          (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ largeFourierSet d ε)).card : ℝ) +
            (2 * (N₀ : ℝ) + 1) := by
      have hcast :
          (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ Bᶜ)).card : ℝ) ≤
            (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n => n ∈ largeFourierSet d ε)).card : ℝ) +
              ((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card : ℝ) := by
        exact_mod_cast hcard_le
      linarith [hIcc_card]
    have hdiv := div_le_div_of_nonneg_right hcard_R (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) + 1)
    rw [add_div] at hdiv
    convert hdiv

private def blocksNum (d m r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, (d - 1) * d ^ (2 * i + m + 1)

private lemma blocksNum_lt {d : ℕ} (hd : 3 ≤ d) (m r : ℕ) :
    blocksNum d m r < d ^ (2 * r + m + 1) := by
  induction r with
  | zero =>
    simp [blocksNum]
    exact pow_pos (by omega) _
  | succ r ih =>
    unfold blocksNum at ih ⊢
    rw [Finset.sum_range_succ]
    have hle1 : ∑ i ∈ Finset.range r, (d - 1) * d ^ (2 * i + m + 1) < d ^ (2 * r + m + 1) := ih
    have hle2 : d ^ (2 * r + m + 1) ≤ d ^ (2 * r + m + 2) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have h3 : (d - 1) * d ^ (2 * r + m + 1) + d ^ (2 * r + m + 1) = d ^ (2 * r + m + 2) := by
      calc (d - 1) * d ^ (2 * r + m + 1) + d ^ (2 * r + m + 1)
          = (d - 1 + 1) * d ^ (2 * r + m + 1) := by ring
        _ = d * d ^ (2 * r + m + 1) := by congr 1; omega
        _ = d ^ (2 * r + m + 2) := by ring
    have h4 : d ^ (2 * r + m + 2) ≤ d ^ (2 * (r + 1) + m + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma digit_add_mul_pow {d A c K j : ℕ} (hd : 0 < d) (hA : A < d ^ K) (hc : c < d) :
    digit d (A + c * d ^ K) j =
      if j < K then digit d A j else if j = K then c else 0 := by
  unfold digit
  by_cases h1 : j < K
  · rw [if_pos h1]
    have hdvd : d ∣ d ^ (K - j) := dvd_pow_self d (by omega)
    have hpow : d ^ K = d ^ j * d ^ (K - j) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc, mul_comm c (d ^ j), mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hd j)]
    rcases hdvd with ⟨q, hq⟩
    rw [hq, mul_comm, mul_assoc, Nat.add_mul_mod_self_left]
  · rw [if_neg h1]
    by_cases h2 : j = K
    · subst h2
      rw [if_pos rfl, mul_comm c (d ^ j), Nat.add_mul_div_left _ _ (pow_pos hd j),
        Nat.div_eq_of_lt hA, zero_add, Nat.mod_eq_of_lt hc]
    · rw [if_neg h2]
      have hgt : K + 1 ≤ j := by omega
      have hlt : A + c * d ^ K < d ^ j := by
        have hc1 : c ≤ d - 1 := by omega
        have hmul : c * d ^ K ≤ (d - 1) * d ^ K := Nat.mul_le_mul_right _ hc1
        have hsum : (d - 1) * d ^ K + d ^ K = d ^ (K + 1) := by
          calc (d - 1) * d ^ K + d ^ K = (d - 1 + 1) * d ^ K := by ring
            _ = d * d ^ K := by congr 1; omega
            _ = d ^ (K + 1) := by rw [pow_succ']
        have hpow : d ^ (K + 1) ≤ d ^ j := Nat.pow_le_pow_right hd hgt
        omega
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

private lemma blocksNum_digit {d : ℕ} (hd : 3 ≤ d) (m r j : ℕ) :
    digit d (blocksNum d m r) j =
      if ∃ i ∈ Finset.range r, j = 2 * i + m + 1 then d - 1 else 0 := by
  induction r generalizing j with
  | zero =>
    simp [blocksNum, digit]
  | succ r ih =>
    unfold blocksNum
    rw [Finset.sum_range_succ]
    change digit d (blocksNum d m r + (d - 1) * d ^ (2 * r + m + 1)) j = _
    rw [digit_add_mul_pow (by omega) (blocksNum_lt hd m r) (by omega)]
    by_cases h1 : j < 2 * r + m + 1
    · rw [if_pos h1, ih]
      congr 1
      apply propext
      simp only [Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        have : i ≠ r := by omega
        exact ⟨i, by omega, rfl⟩
    · rw [if_neg h1]
      by_cases h2 : j = 2 * r + m + 1
      · rw [if_pos h2]
        symm
        rw [if_pos]
        exact ⟨r, Finset.mem_range.mpr (Nat.lt_succ_self r), h2⟩
      · rw [if_neg h2]
        symm
        rw [if_neg]
        rintro ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        omega

private lemma blocksNum_onlyExtremal {d : ℕ} (hd : 3 ≤ d) (m r : ℕ) :
    onlyExtremalDigits d (blocksNum d m r) := by
  intro j
  rw [blocksNum_digit hd m r j]
  split_ifs <;> tauto

private lemma blocksNum_trans_bound {d : ℕ} (hd : 3 ≤ d) (m r : ℕ) (hr : 1 ≤ r) :
    transCount d (blocksNum d m r) ≤ 2 * r ∧ 2 * r ≤ badPosCount d (blocksNum d m r) := by
  let S₁ : Finset ℕ := (Finset.range r).image (fun i => 2 * i + m + 1)
  let S₂ : Finset ℕ := (Finset.range r).image (fun i => 2 * i + m + 2)
  have hS₁_card : S₁.card ≤ r := Finset.card_image_le.trans_eq (Finset.card_range r)
  have hS₂_card : S₂.card ≤ r := Finset.card_image_le.trans_eq (Finset.card_range r)
  have hw_ge : 2 * r + m + 1 ≤ blocksNum d m r := by
    unfold blocksNum
    have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    have hterm : (d - 1) * d ^ (2 * (r - 1) + m + 1) ≤
        ∑ i ∈ Finset.range r, (d - 1) * d ^ (2 * i + m + 1) :=
      Finset.single_le_sum (f := fun i => (d - 1) * d ^ (2 * i + m + 1))
        (fun _ _ => Nat.zero_le _) hmem
    have hpow : 2 * r + m + 1 ≤ 2 * d ^ (2 * (r - 1) + m + 1) := by
      have hk := three_pow_gt (2 * (r - 1) + m + 1)
      have hp : 3 ^ (2 * (r - 1) + m + 1) ≤ d ^ (2 * (r - 1) + m + 1) :=
        Nat.pow_le_pow_left hd _
      have h2r : 2 * r + m + 1 ≤ 2 * (2 * (r - 1) + m + 1) + 1 := by omega
      have hpos : 1 ≤ d ^ (2 * (r - 1) + m + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hd2 : 2 ≤ d - 1 := by omega
    calc 2 * r + m + 1 ≤ 2 * d ^ (2 * (r - 1) + m + 1) := hpow
      _ ≤ (d - 1) * d ^ (2 * (r - 1) + m + 1) := Nat.mul_le_mul_right _ hd2
      _ ≤ blocksNum d m r := hterm
  constructor
  · have hsub : (Finset.range (blocksNum d m r + 1)).filter
        (fun j => 0 < j ∧ digit d (blocksNum d m r) j ≠ digit d (blocksNum d m r) (j - 1)) ⊆
        S₁ ∪ S₂ := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rcases hj.2 with ⟨hjpos, hne⟩
      rw [blocksNum_digit hd m r j, blocksNum_digit hd m r (j - 1)] at hne
      rw [Finset.mem_union]
      by_cases hA : ∃ i ∈ Finset.range r, j = 2 * i + m + 1
      · left; exact Finset.mem_image.mpr (by rcases hA with ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩)
      · right
        rw [if_neg hA] at hne
        have hB : ∃ i ∈ Finset.range r, j - 1 = 2 * i + m + 1 := by
          by_contra hnot
          rw [if_neg hnot] at hne
          exact hne rfl
        rcases hB with ⟨i, hi, hjeq⟩
        exact Finset.mem_image.mpr ⟨i, hi, by omega⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S₁ S₂).trans (by omega))
  · have hS₁_inj : Set.InjOn (fun i => 2 * i + m + 1) (Finset.range r) := by
      intro a _ b _ h; dsimp only at h; omega
    have hS₂_inj : Set.InjOn (fun i => 2 * i + m + 2) (Finset.range r) := by
      intro a _ b _ h; dsimp only at h; omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_image] at hj1 hj2
      rcases hj1 with ⟨a, _, rfl⟩
      rcases hj2 with ⟨b, _, hab⟩
      omega
    have hcard_union : (S₁ ∪ S₂).card = 2 * r := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn hS₁_inj, Finset.card_image_of_injOn hS₂_inj,
        Finset.card_range]
      ring
    have hsub : S₁ ∪ S₂ ⊆ (Finset.range (blocksNum d m r + 1)).filter fun j =>
        (digit d (blocksNum d m r) j ≠ 0 ∧ digit d (blocksNum d m r) j ≠ d - 1) ∨
          (0 < j ∧ digit d (blocksNum d m r) j ≠ digit d (blocksNum d m r) (j - 1)) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range]
      rw [Finset.mem_union] at hj
      rcases hj with hj1 | hj2
      · rw [Finset.mem_image] at hj1
        rcases hj1 with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
        rw [blocksNum_digit hd m r (2 * i + m + 1), blocksNum_digit hd m r (2 * i + m + 1 - 1)]
        rw [if_pos ⟨i, Finset.mem_range.mpr hi, rfl⟩]
        have hnot : ¬∃ k ∈ Finset.range r, 2 * i + m + 1 - 1 = 2 * k + m + 1 := by
          rintro ⟨k, _, hk⟩; omega
        rw [if_neg hnot]
        omega
      · rw [Finset.mem_image] at hj2
        rcases hj2 with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
        rw [blocksNum_digit hd m r (2 * i + m + 2), blocksNum_digit hd m r (2 * i + m + 2 - 1)]
        have hnot : ¬∃ k ∈ Finset.range r, 2 * i + m + 2 = 2 * k + m + 1 := by
          rintro ⟨k, _, hk⟩; omega
        rw [if_neg hnot]
        have hyes : ∃ k ∈ Finset.range r, 2 * i + m + 2 - 1 = 2 * k + m + 1 :=
          ⟨i, Finset.mem_range.mpr hi, by omega⟩
        rw [if_pos hyes]
        omega
    rw [← hcard_union]
    exact Finset.card_le_card hsub

private lemma blocksNum_pos_and_strictMono {d : ℕ} (hd : 3 ≤ d) (r : ℕ) (hr : 1 ≤ r) :
    (∀ m : ℕ, m ≤ blocksNum d m r) ∧ StrictMono (fun m : ℕ => blocksNum d m r) := by
  have hw0 : 1 ≤ blocksNum d 0 r := by
    unfold blocksNum
    have hmem : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    have hterm : (d - 1) * d ^ (2 * 0 + 0 + 1) ≤
        ∑ i ∈ Finset.range r, (d - 1) * d ^ (2 * i + 0 + 1) :=
      Finset.single_le_sum (f := fun i => (d - 1) * d ^ (2 * i + 0 + 1))
        (fun _ _ => Nat.zero_le _) hmem
    have : 1 ≤ (d - 1) * d ^ (2 * 0 + 0 + 1) :=
      Nat.mul_pos (by omega) (pow_pos (by omega) _)
    exact this.trans hterm
  have hmul : ∀ m : ℕ, blocksNum d (m + 1) r = d * blocksNum d m r := by
    intro m
    unfold blocksNum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 2 * i + (m + 1) + 1 = (2 * i + m + 1) + 1 by omega, pow_succ']
    ring
  have hpow : ∀ m : ℕ, blocksNum d m r = d ^ m * blocksNum d 0 r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [hmul, ih, pow_succ']; ring
  constructor
  · intro m
    have h1 : m < 3 ^ m := three_pow_gt m
    have h2 : 3 ^ m ≤ d ^ m := Nat.pow_le_pow_left hd m
    have h3 : d ^ m ≤ d ^ m * blocksNum d 0 r := Nat.le_mul_of_pos_right _ hw0
    rw [hpow m]
    exact (h1.trans_le (h2.trans h3)).le
  · intro a b hab
    dsimp only
    rw [hpow a, hpow b]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) hab) hw0

private lemma tailCosProd_le_one {d : ℕ} (hd : 3 ≤ d) : tailCosProd d ≤ 1 := by
  unfold tailCosProd
  have hlim : Tendsto
      (fun N : ℕ => ∏ ℓ ∈ Finset.range N, Real.cos (Real.pi / (d : ℝ) ^ (ℓ + 1)))
      atTop (nhds (∏' ℓ : ℕ, Real.cos (Real.pi / (d : ℝ) ^ (ℓ + 1)))) :=
    (multipliable_cos_div_pow hd Real.pi).tendsto_prod_tprod_nat
  exact le_of_tendsto hlim (Eventually.of_forall fun N =>
    Finset.prod_le_one (fun ℓ _ => by
      apply Real.cos_nonneg_of_mem_Icc
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      constructor
      · have : 0 < Real.pi / (d : ℝ) ^ (ℓ + 1) := by positivity
        linarith [Real.pi_pos]
      · rw [div_le_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
        calc (2 : ℝ) ≤ 3 := by norm_num
          _ = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos ℓ)
          _ ≤ (d : ℝ) ^ (ℓ + 1) := pow_le_pow_left₀ (by norm_num) hd3 _)
      (fun ℓ _ => Real.cos_le_one _))

private lemma no_minimal_B {d : ℕ} (hd : 3 ≤ d) {B : Set ℤ} (hB : PosLiminfOn d Bᶜ) :
    ∃ B' : Set ℤ, B' ⊂ B ∧ (B \ B').Infinite ∧ PosLiminfOn d B'ᶜ := by
  rcases hB with ⟨c, hc0, N₀, hN₀⟩
  set q := Real.cos (Real.pi / (d : ℝ) ^ 2)
  obtain ⟨hq0, hq1⟩ := cos_pi_div_sq_pos_lt_one hd
  have hpow : Tendsto (fun k : ℕ => q ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  obtain ⟨K, hK⟩ := (hpow.eventually (gt_mem_nhds hc0)).exists
  let r := K + 1
  have hr : 1 ≤ r := Nat.le_add_left 1 K
  have hq2r : q ^ (2 * r) < c := by
    have hle : 2 * r ≥ K := by omega
    exact (pow_le_pow_of_le_one hq0.le hq1.le hle).trans_lt hK
  obtain ⟨hle_m, hstrict⟩ := blocksNum_pos_and_strictMono hd r hr
  let S' : Set ℤ := {n : ℤ | ∃ m : ℕ, N₀ ≤ m ∧ n = (blocksNum d m r : ℤ)}
  have hS'_sub : S' ⊆ B := by
    rintro n ⟨m, hm, rfl⟩
    by_contra hnot
    have hmem : (blocksNum d m r : ℤ) ∈ Bᶜ := hnot
    have hge : (N₀ : ℤ) ≤ |(blocksNum d m r : ℤ)| := by
      rw [Int.abs_natCast]
      exact_mod_cast hm.trans (hle_m m)
    have hc_le : c ≤ |cantorFourier d (blocksNum d m r : ℤ)| := hN₀ _ hmem hge
    have hub : |cantorFourier d (blocksNum d m r : ℤ)| ≤ q ^ (2 * r) := by
      have h1 := abs_cantorFourier_le_badPosCount hd (blocksNum d m r : ℤ)
      have h2 := (blocksNum_trans_bound hd m r hr).2
      change |cantorFourier d (blocksNum d m r : ℤ)| ≤ q ^ badPosCount d (blocksNum d m r) at h1
      have h3 : q ^ badPosCount d (blocksNum d m r) ≤ q ^ (2 * r) :=
        pow_le_pow_of_le_one hq0.le hq1.le h2
      exact h1.trans h3
    linarith
  have hS'_inf : S'.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => (blocksNum d (k + N₀) r : ℤ)) ?_ ?_
    · intro a b hab
      have hnat : blocksNum d (a + N₀) r = blocksNum d (b + N₀) r := Int.ofNat.inj hab
      have heq := hstrict.injective hnat
      omega
    · intro k
      exact ⟨k + N₀, Nat.le_add_left N₀ k, rfl⟩
  refine ⟨B \ S', ?_, ?_, ?_⟩
  · refine ⟨Set.sdiff_subset, ?_⟩
    intro hsub
    obtain ⟨x, hx⟩ := hS'_inf.nonempty
    exact (hsub (hS'_sub hx)).2 hx
  · have hdiff : B \ (B \ S') = S' := by
      ext x
      simp only [Set.mem_sdiff]
      exact ⟨fun ⟨_, h⟩ => by by_contra hx; exact h ⟨‹_›, hx⟩,
             fun hx => ⟨hS'_sub hx, fun h => h.2 hx⟩⟩
    rw [hdiff]
    exact hS'_inf
  · let c' := min c ((tailCosProd d) ^ (2 * r + 1))
    have hc'0 : 0 < c' := lt_min hc0 (pow_pos (tailCosProd_pos hd) _)
    refine ⟨c', hc'0, N₀, fun n hn hge => ?_⟩
    have hn' : n ∈ Bᶜ ∪ S' := by
      change n ∉ B \ S' at hn
      by_cases hns : n ∈ S'
      · exact Or.inr hns
      · exact Or.inl fun hnB => hn ⟨hnB, hns⟩
    rcases hn' with hnB | ⟨m, _, rfl⟩
    · exact (min_le_left _ _).trans (hN₀ n hnB hge)
    · have hlb := tailCosProd_pow_le_abs_cantorFourier hd (blocksNum d m r : ℤ)
        (blocksNum_onlyExtremal hd m r)
      have htr := (blocksNum_trans_bound hd m r hr).1
      have hpow_le : (tailCosProd d) ^ (2 * r + 1) ≤
          (tailCosProd d) ^ (transCount d (blocksNum d m r) + 1) :=
        pow_le_pow_of_le_one (tailCosProd_pos hd).le (tailCosProd_le_one hd) (by omega)
      exact (min_le_right _ _).trans (hpow_le.trans hlb)

private lemma no_maximal_B {d : ℕ} {B : Set ℤ} (hinf : Bᶜ.Infinite)
    (hB : PosLiminfOn d Bᶜ) :
    ∃ B' : Set ℤ, B ⊂ B' ∧ B'ᶜ.Infinite ∧ PosLiminfOn d B'ᶜ := by
  obtain ⟨x, hx⟩ := hinf.nonempty
  refine ⟨insert x B, Set.ssubset_insert hx, ?_, ?_⟩
  · have heq : (insert x B)ᶜ = Bᶜ \ {x} := by ext y; simp [and_comm]
    rw [heq]
    exact hinf.sdiff (Set.finite_singleton x)
  · rcases hB with ⟨c, hc0, N₀, hN₀⟩
    refine ⟨c, hc0, N₀, fun n hn hge => ?_⟩
    have hnB : n ∈ Bᶜ := fun hn' => hn (Set.mem_insert_of_mem x hn')
    exact hN₀ n hnB hge

theorem main_proof :
    ∀ d : ℕ, 3 ≤ d →
      (∀ n : ℤ, Multipliable (fun k : ℕ => Real.cos (Real.pi * (n : ℝ) / (d : ℝ) ^ (k + 1)))) ∧
      (∀ n : ℤ,
        |cantorFourier d n| ≤
          (Real.cos (Real.pi / (d : ℝ) ^ 2)) ^ badPosCount d n.natAbs) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ K : ℕ, ∀ n ∈ largeFourierSet d ε, badPosCount d n.natAbs ≤ K) ∧
      (0 < tailCosProd d ∧
        (∀ n : ℤ, onlyExtremalDigits d n.natAbs →
          (tailCosProd d) ^ (transCount d n.natAbs + 1) ≤ |cantorFourier d n|) ∧
        (∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ε < (tailCosProd d) ^ (r + 1) →
          ∀ n : ℤ, onlyExtremalDigits d n.natAbs → transCount d n.natAbs ≤ r →
            n ∈ largeFourierSet d ε) ∧
        (∀ ε : ℝ, 0 < ε → ε < tailCosProd d → (largeFourierSet d ε).Infinite)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → hasZeroDensity (largeFourierSet d ε)) ∧
      (∀ B : Set ℤ, PosLiminfOn d Bᶜ → hasZeroDensity Bᶜ) ∧
      (∀ B : Set ℤ, PosLiminfOn d Bᶜ →
        ∃ B' : Set ℤ, B' ⊂ B ∧ (B \ B').Infinite ∧ PosLiminfOn d (B'ᶜ)) ∧
      (∀ B : Set ℤ, Bᶜ.Infinite → PosLiminfOn d Bᶜ →
        ∃ B' : Set ℤ, B ⊂ B' ∧ B'ᶜ.Infinite ∧ PosLiminfOn d (B'ᶜ)) := by
  intro d hd
  refine ⟨cantorFourier_multipliable hd, abs_cantorFourier_le_badPosCount hd,
    fun ε hε0 _ => exists_badPosCount_bound hd hε0, ?_,
    fun ε hε0 _ => largeFourierSet_zeroDensity hd hε0,
    fun _ hB => posLiminfOn_zeroDensity hd hB,
    fun _ hB => no_minimal_B hd hB,
    fun _ hinf hB => no_maximal_B hinf hB⟩
  refine ⟨tailCosProd_pos hd, tailCosProd_pow_le_abs_cantorFourier hd, ?_,
    fun ε _ hε => largeFourierSet_infinite hd hε⟩
  intro r ε _ hε n hext htr
  change ε < |cantorFourier d n|
  have hlb := tailCosProd_pow_le_abs_cantorFourier hd n hext
  have hpow_le : (tailCosProd d) ^ (r + 1) ≤ (tailCosProd d) ^ (transCount d n.natAbs + 1) :=
    pow_le_pow_of_le_one (tailCosProd_pos hd).le (tailCosProd_le_one hd) (by omega)
  exact hε.trans_le (hpow_le.trans hlb)

end MO328019Proof

theorem OMA.solution : type_of% @OMA.S_mo_328019.main := MO328019Proof.main_proof
