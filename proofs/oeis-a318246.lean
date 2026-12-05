import OMAStatements.S_oeis_a318246
-- Credit: @LordMike. Shortened from the proof by @nijv.
open Finset Nat Real



open Filter Topology
open scoped Finset

namespace A318246Proof

private lemma two_mul_sum_Icc_one (k : ℕ) :
    2 * (Icc 1 k).sum id = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    simp only [id_eq] at ih ⊢
    linarith

private lemma pow_le_a {m n : ℕ} (hn : 10 ≤ n) :
    m ^ (n * (Nat.sqrt (2 * n) - 2)) ≤ OMA.S_oeis_a318246.a m n := by
  set k := Nat.sqrt (2 * n) - 2
  have hsq_ge : 4 ≤ Nat.sqrt (2 * n) := by
    rw [Nat.le_sqrt]
    omega
  have hk_ge : 2 ≤ k := by omega
  have hk2 : k + 2 = Nat.sqrt (2 * n) := by omega
  have hsq_le : (k + 2) * (k + 2) ≤ 2 * n := by
    rw [hk2]
    exact sqrt_le (2 * n)
  have hsum_k : 2 * (Icc 1 k).sum id = k * (k + 1) := two_mul_sum_Icc_one k
  have hsum_le : (Icc 1 k).sum id ≤ n := by nlinarith
  have hsum_ge_k : k ≤ (Icc 1 k).sum id := by nlinarith
  set R := n - (Icc 1 k).sum id
  set s₀ : Finset ℕ := insert (k + R) (Icc 1 (k - 1))
  have hnotmem : k + R ∉ Icc 1 (k - 1) := by
    simp only [mem_Icc]
    omega
  have hsub : s₀ ⊆ Icc 1 n := by
    intro x hx
    simp only [s₀, mem_insert, mem_Icc] at hx ⊢
    rcases hx with rfl | ⟨h1, h2⟩
    · omega
    · omega
  have hsum_k_split : (Icc 1 k).sum id = (Icc 1 (k - 1)).sum id + k := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1)]
    simp only [id_eq, ← h1]
  have hsum_s0 : s₀.sum id = n := by
    rw [sum_insert hnotmem]
    change k + R + (Icc 1 (k - 1)).sum id = n
    omega
  have hcard_s0 : s₀.card = k := by
    rw [card_insert_of_notMem hnotmem, card_Icc]
    omega
  have hs0_mem : s₀ ∈ (Icc 1 n).powerset.filter (fun s => s.sum id = n) := by
    rw [mem_filter, mem_powerset]
    exact ⟨hsub, hsum_s0⟩
  have hle_a : m ^ (n * s₀.card) ≤ OMA.S_oeis_a318246.a m n := by
    unfold OMA.S_oeis_a318246.a
    exact single_le_sum (f := fun s => m ^ (n * s.card))
      (fun _ _ => zero_le _) hs0_mem
  rwa [hcard_s0] at hle_a

private lemma log_a_lower {m n : ℕ} (hm : 1 < m) (hn : 10 ≤ n) :
    log (m : ℝ) * ((n : ℝ) * (Real.sqrt (2 * (n : ℝ)) - 3)) ≤
      log (OMA.S_oeis_a318246.a m n : ℝ) := by
  set k := Nat.sqrt (2 * n) - 2
  have hsq_ge : 4 ≤ Nat.sqrt (2 * n) := by
    rw [Nat.le_sqrt]
    omega
  have hk2 : k + 2 = Nat.sqrt (2 * n) := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := cast_pos.mpr (by omega)
  have hlogm_pos : 0 < log (m : ℝ) := log_pos (by exact_mod_cast hm)
  have hpow_le : ((m ^ (n * k) : ℕ) : ℝ) ≤ (OMA.S_oeis_a318246.a m n : ℝ) := by
    exact_mod_cast pow_le_a hn
  have hpow_pos : (0 : ℝ) < ((m ^ (n * k) : ℕ) : ℝ) := by
    rw [cast_pow]
    exact pow_pos hm_pos _
  have hlog1 : log (m : ℝ) * ((n : ℝ) * (k : ℝ)) ≤
      log (OMA.S_oeis_a318246.a m n : ℝ) := by
    have h := log_le_log hpow_pos hpow_le
    rw [cast_pow, Real.log_pow, cast_mul] at h
    linarith
  have hsq_le_k3 : Real.sqrt (2 * (n : ℝ)) - 3 ≤ (k : ℝ) := by
    have hlt : 2 * (n : ℝ) < ((k : ℝ) + 3) ^ 2 := by
      have : 2 * n < (k + 3) * (k + 3) := by
        have hlt' := lt_succ_sqrt (2 * n)
        rw [← hk2] at hlt'
        exact hlt'
      exact_mod_cast (by nlinarith : 2 * n < (k + 3) ^ 2)
    have hlt2 : Real.sqrt (2 * (n : ℝ)) < (k : ℝ) + 3 := by
      rw [sqrt_lt' (by positivity)]
      exact hlt
    linarith
  have hmul : log (m : ℝ) * ((n : ℝ) * (Real.sqrt (2 * (n : ℝ)) - 3)) ≤
      log (m : ℝ) * ((n : ℝ) * (k : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hlogm_pos)
    exact mul_le_mul_of_nonneg_left hsq_le_k3 (cast_nonneg n)
  exact le_trans hmul hlog1

private lemma card_mul_succ_le_two_sum (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card * (s.card + 1) ≤ 2 * s.sum id := by
  induction s using induction_on_max with
  | empty => simp
  | insert a t hmax ih =>
    have ha_pos : 1 ≤ a := hs a (mem_insert_self a t)
    have ht_pos : ∀ x ∈ t, 1 ≤ x := fun x hx => hs x (mem_insert_of_mem hx)
    have ha_notmem : a ∉ t := fun h => lt_irrefl a (hmax a h)
    have ht_sub : t ⊆ Icc 1 (a - 1) := by
      intro x hx
      rw [mem_Icc]
      exact ⟨ht_pos x hx, le_sub_one_of_lt (hmax x hx)⟩
    have ht_card : t.card ≤ a - 1 := by
      calc t.card ≤ (Icc 1 (a - 1)).card := card_le_card ht_sub
        _ = a - 1 := by rw [card_Icc]; omega
    have ht_le : t.card + 1 ≤ a := by omega
    rw [card_insert_of_notMem ha_notmem, sum_insert ha_notmem]
    have hih := ih ht_pos
    simp only [id_eq] at hih ⊢
    nlinarith

private lemma term_le_exp {m n : ℕ} (hm : 1 < m) {s : Finset ℕ}
    (hs : s ∈ (Icc 1 n).powerset.filter (fun s => s.sum id = n)) :
    ((m ^ (n * s.card) : ℕ) : ℝ) ≤
      exp (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) := by
  rw [mem_filter, mem_powerset] at hs
  rcases hs with ⟨hsub, hsum⟩
  have hpos : ∀ x ∈ s, 1 ≤ x := fun x hx => (mem_Icc.mp (hsub hx)).1
  have hk_sq : (s.card : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
    have h1 := card_mul_succ_le_two_sum s hpos
    rw [hsum] at h1
    exact_mod_cast (by nlinarith : s.card ^ 2 ≤ 2 * n)
  have hk_le_sq : (s.card : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := le_sqrt_of_sq_le hk_sq
  have hm_pos : (0 : ℝ) < (m : ℝ) := cast_pos.mpr (by omega)
  have hlogm_pos : 0 < log (m : ℝ) := log_pos (by exact_mod_cast hm)
  have hpow_pos : (0 : ℝ) < ((m ^ (n * s.card) : ℕ) : ℝ) := by
    rw [cast_pow]
    exact pow_pos hm_pos _
  rw [← exp_log hpow_pos]
  apply exp_le_exp.mpr
  rw [cast_pow, Real.log_pow, cast_mul]
  have hmul : (n : ℝ) * (s.card : ℝ) * log (m : ℝ) ≤
      (n : ℝ) * Real.sqrt (2 * (n : ℝ)) * log (m : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hlogm_pos)
    exact mul_le_mul_of_nonneg_left hk_le_sq (cast_nonneg n)
  linarith

private lemma geom_sum_Icc (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ k ∈ Icc 1 n, r ^ k = r - r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    ring

private lemma card_filter_le_exp {n : ℕ} (hn : 1 ≤ n) :
    (((Icc 1 n).powerset.filter (fun s => s.sum id = n)).card : ℝ) ≤
      exp (2 * Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := cast_pos.mpr (by omega)
  set t := 1 / Real.sqrt (n : ℝ)
  have ht_pos : 0 < t := one_div_pos.mpr (sqrt_pos.mpr hn_pos)
  set S := (Icc 1 n).powerset.filter (fun s => s.sum id = n)
  have h1 : (S.card : ℝ) * exp (-(n : ℝ) * t) ≤
      ∏ k ∈ Icc 1 n, (1 + exp (-(k : ℝ) * t)) := by
    rw [prod_one_add]
    have hsub : S ⊆ (Icc 1 n).powerset := filter_subset _ _
    have h2 : ∑ s ∈ S, ∏ k ∈ s, exp (-(k : ℝ) * t) ≤
        ∑ s ∈ (Icc 1 n).powerset, ∏ k ∈ s, exp (-(k : ℝ) * t) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ =>
        prod_nonneg (fun k _ => le_of_lt (exp_pos _)))
    have h3 : ∑ s ∈ S, ∏ k ∈ s, exp (-(k : ℝ) * t) =
        (S.card : ℝ) * exp (-(n : ℝ) * t) := by
      have hterm : ∀ s ∈ S, ∏ k ∈ s, exp (-(k : ℝ) * t) = exp (-(n : ℝ) * t) := by
        intro s hs
        rw [← exp_sum]
        congr 1
        have hsum : s.sum id = n := (mem_filter.mp hs).2
        have hsum_r : ∑ k ∈ s, (k : ℝ) = (n : ℝ) := by
          rw [← cast_sum]
          exact_mod_cast hsum
        calc ∑ k ∈ s, -(k : ℝ) * t = -(∑ k ∈ s, (k : ℝ)) * t := by
              rw [← sum_mul, sum_neg_distrib]
          _ = -(n : ℝ) * t := by rw [hsum_r]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    linarith
  have hprod_le : ∏ k ∈ Icc 1 n, (1 + exp (-(k : ℝ) * t)) ≤
      exp (∑ k ∈ Icc 1 n, exp (-(k : ℝ) * t)) := by
    rw [exp_sum]
    apply Finset.prod_le_prod
    · intro k _
      positivity
    · intro k _
      linarith [add_one_le_exp (exp (-(k : ℝ) * t))]
  have hsum_le : ∑ k ∈ Icc 1 n, exp (-(k : ℝ) * t) ≤ 1 / t := by
    set r := exp (-t)
    have hr_pos : 0 < r := exp_pos _
    have hr_lt1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
    have hrew : ∑ k ∈ Icc 1 n, exp (-(k : ℝ) * t) =
        ∑ k ∈ Icc 1 n, r ^ k := by
      apply sum_congr rfl
      intro k _
      rw [← exp_nat_mul]
      congr 1
      ring
    rw [hrew]
    have hgeom := geom_sum_Icc r n
    have h1mr : 0 < 1 - r := by linarith
    have hle_div : ∑ k ∈ Icc 1 n, r ^ k ≤ r / (1 - r) := by
      rw [le_div_iff₀ h1mr, mul_comm]
      have : 0 ≤ r ^ (n + 1) := pow_nonneg (le_of_lt hr_pos) _
      linarith
    have hr_div : r / (1 - r) = 1 / (exp t - 1) := by
      have hexp_ne : exp t ≠ 0 := ne_of_gt (exp_pos t)
      have hr_inv : r = (exp t)⁻¹ := exp_neg t
      have hsub_ne : exp t - 1 ≠ 0 := by
        linarith [add_one_le_exp t]
      rw [hr_inv]
      field_simp
    have hdiv_le : 1 / (exp t - 1) ≤ 1 / t := by
      apply one_div_le_one_div_of_le ht_pos
      linarith [add_one_le_exp t]
    linarith
  have hcomb : (S.card : ℝ) * exp (-(n : ℝ) * t) ≤ exp (1 / t) :=
    le_trans h1 (le_trans hprod_le (exp_le_exp.mpr hsum_le))
  have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (exp_pos ((n : ℝ) * t)))
  rw [mul_assoc, ← exp_add, ← exp_add] at hmul
  have hzero : -(n : ℝ) * t + (n : ℝ) * t = 0 := by ring
  rw [hzero, exp_zero, mul_one] at hmul
  have hexp_eq : 1 / t + (n : ℝ) * t = 2 * Real.sqrt (n : ℝ) := by
    simp only [t]
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := sqrt_pos.mpr hn_pos
    have hsq_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt (le_of_lt hn_pos)
    field_simp
    linarith
  rwa [hexp_eq] at hmul

private lemma log_a_upper {m n : ℕ} (hm : 1 < m) (hn : 10 ≤ n) :
    log (OMA.S_oeis_a318246.a m n : ℝ) ≤
      log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))) + 2 * Real.sqrt (n : ℝ) := by
  have ha_pos : (0 : ℝ) < (OMA.S_oeis_a318246.a m n : ℝ) := by
    have h1 := pow_le_a (m := m) hn
    have h2 : 0 < m ^ (n * (Nat.sqrt (2 * n) - 2)) := pow_pos (by omega) _
    exact_mod_cast lt_of_lt_of_le h2 h1
  set S := (Icc 1 n).powerset.filter (fun s => s.sum id = n)
  have ha_le : (OMA.S_oeis_a318246.a m n : ℝ) ≤
      exp (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))) + 2 * Real.sqrt (n : ℝ)) := by
    have hcast : (OMA.S_oeis_a318246.a m n : ℝ) =
        ∑ s ∈ S, ((m ^ (n * s.card) : ℕ) : ℝ) := by
      unfold OMA.S_oeis_a318246.a
      rw [cast_sum]
    rw [hcast]
    calc ∑ s ∈ S, ((m ^ (n * s.card) : ℕ) : ℝ)
        ≤ ∑ _s ∈ S, exp (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) :=
          sum_le_sum (fun s hs => term_le_exp hm hs)
      _ = (S.card : ℝ) * exp (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ exp (2 * Real.sqrt (n : ℝ)) *
            exp (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right (card_filter_le_exp (by omega)) (le_of_lt (exp_pos _))
      _ = exp (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))) +
            2 * Real.sqrt (n : ℝ)) := by
          rw [← exp_add, add_comm]
  have hlog := log_le_log ha_pos ha_le
  rwa [log_exp] at hlog

private lemma sqrt_two_mul_rpow_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := cast_pos.mpr (by omega)
  have h32 : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
  rw [h32, rpow_add hn_pos, rpow_one, ← sqrt_eq_rpow,
    sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma tendsto_sqrt_two_nat :
    Tendsto (fun n : ℕ => Real.sqrt (2 * (n : ℝ))) atTop atTop :=
  (Filter.tendsto_atTop_atTop.mpr fun b => by
    refine ⟨max 0 (b ^ 2), fun x hx => ?_⟩
    exact le_sqrt_of_sq_le (le_trans (le_max_right 0 (b ^ 2)) hx)).comp
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)

private lemma main_proof :
    ∀ m : ℕ, 1 < m →
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => log (OMA.S_oeis_a318246.a m n : ℝ))
        (fun n : ℕ => log (m : ℝ) * (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) / 2)) := by
  intro m hm
  have hlogm_pos : 0 < log (m : ℝ) := log_pos (by exact_mod_cast hm)
  set f : ℕ → ℝ := fun n => log (OMA.S_oeis_a318246.a m n : ℝ)
  set h : ℕ → ℝ := fun n => log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ)))
  set g : ℕ → ℝ := fun n =>
    log (m : ℝ) * (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) / 2)
  have hh_ne : ∀ᶠ n : ℕ in atTop, h n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 10] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := sqrt_pos.mpr (by positivity)
    dsimp only [h]
    exact ne_of_gt (by positivity)
  have hfh : Asymptotics.IsEquivalent atTop f h := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hh_ne]
    set lo : ℕ → ℝ := fun n => 1 - 3 / Real.sqrt (2 * (n : ℝ))
    set hi : ℕ → ℝ := fun n => 1 + 2 / (log (m : ℝ) * Real.sqrt 2 * (n : ℝ))
    have hlo_tend : Tendsto lo atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 3 / Real.sqrt (2 * (n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_sqrt_two_nat
      simpa [lo] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hhi_tend : Tendsto hi atTop (𝓝 1) := by
      have hc_pos : 0 < log (m : ℝ) * Real.sqrt 2 := by positivity
      have h1 : Tendsto (fun n : ℕ => 2 / (log (m : ℝ) * Real.sqrt 2 * (n : ℝ)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)
      simpa [hi] using (tendsto_const_nhds (x := (1 : ℝ))).add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 10] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := sqrt_pos.mpr (by positivity)
      have hh_pos : 0 < h n := by dsimp only [h]; positivity
      have hlow := log_a_lower hm hn
      have hdiv := div_le_div_of_nonneg_right hlow (le_of_lt hh_pos)
      have heq : log (m : ℝ) * ((n : ℝ) * (Real.sqrt (2 * (n : ℝ)) - 3)) / h n = lo n := by
        simp only [h, lo]
        field_simp
      rw [heq] at hdiv
      exact hdiv
    · filter_upwards [Filter.eventually_ge_atTop 10] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hsqn_pos : 0 < Real.sqrt (n : ℝ) := sqrt_pos.mpr hn_pos
      have hsq2_pos : 0 < Real.sqrt 2 := sqrt_pos.mpr (by norm_num)
      have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := sqrt_pos.mpr (by positivity)
      have hh_pos : 0 < h n := by dsimp only [h]; positivity
      have hup := log_a_upper hm hn
      have hdiv := div_le_div_of_nonneg_right hup (le_of_lt hh_pos)
      have hsq_mul : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
        sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (n : ℝ)
      have heq : (log (m : ℝ) * ((n : ℝ) * Real.sqrt (2 * (n : ℝ))) +
          2 * Real.sqrt (n : ℝ)) / h n = hi n := by
        simp only [h, hi, hsq_mul]
        field_simp
        all_goals ring
      rw [heq] at hdiv
      exact hdiv
  have hgh : Asymptotics.IsEquivalent atTop g h := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hh_ne]
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / (2 * Real.sqrt (2 * (n : ℝ)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / (2 * Real.sqrt (2 * (n : ℝ)))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_sqrt_two_nat)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 10] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt (2 * (n : ℝ)) := sqrt_pos.mpr (by positivity)
    simp only [Pi.div_apply, g, h]
    rw [sqrt_two_mul_rpow_eq (by omega)]
    field_simp
    all_goals ring
  exact hfh.trans hgh.symm

end A318246Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a318246.main :=
  A318246Proof.main_proof
