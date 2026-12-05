import OMAStatements.S_mo_267841
import Mathlib

open OMA.S_mo_267841 Filter Topology

private lemma norm_qPoch_le (x q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖qPoch x q n‖ ≤ Real.exp (‖x‖ * (1 - ‖q‖)⁻¹) := by
  calc ‖qPoch x q n‖
      = ∏ i ∈ Finset.range n, ‖1 - x * q ^ i‖ := by simp [qPoch]
    _ ≤ ∏ i ∈ Finset.range n, Real.exp (‖x‖ * ‖q‖ ^ i) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
        calc ‖1 - x * q ^ i‖
            ≤ ‖(1 : ℂ)‖ + ‖x * q ^ i‖ := norm_sub_le 1 (x * q ^ i)
          _ = ‖x‖ * ‖q‖ ^ i + 1 := by simp [add_comm]
          _ ≤ Real.exp (‖x‖ * ‖q‖ ^ i) := Real.add_one_le_exp _
    _ = Real.exp (∑ i ∈ Finset.range n, ‖x‖ * ‖q‖ ^ i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (‖x‖ * (1 - ‖q‖)⁻¹) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
        calc ∑ i ∈ Finset.range n, ‖q‖ ^ i
            ≤ ∑' i : ℕ, ‖q‖ ^ i :=
              (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum
                (Finset.range n) (fun i _ => pow_nonneg (norm_nonneg q) i)
          _ = (1 - ‖q‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg q) hq

private lemma one_sub_sum_le_prod_one_sub {s : Finset ℕ} {f : ℕ → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : 0 ≤ 1 - f a := sub_nonneg.mpr (hf1 a (Finset.mem_insert_self a s))
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    calc 1 - (f a + ∑ i ∈ s, f i)
        ≤ (1 - f a) * (1 - ∑ i ∈ s, f i) := by nlinarith
      _ ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) := mul_le_mul_of_nonneg_left hih ha1

private lemma exists_pos_le_norm_qPoch (d q : ℂ) (hq : ‖q‖ < 1) (hd : ∀ i : ℕ, d * q ^ i ≠ 1) :
    ∃ δ > 0, ∀ n : ℕ, δ ≤ ‖qPoch d q n‖ := by
  have htend : Tendsto (fun N : ℕ => ‖d‖ * ‖q‖ ^ N * (1 - ‖q‖)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖d‖).mul_const
      (1 - ‖q‖)⁻¹
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).2 (1 / 2) (by norm_num)).exists
  let δ₁ : ℝ := ∏ i ∈ Finset.range N, min 1 ‖1 - d * q ^ i‖
  have hδ₁ : 0 < δ₁ := by
    refine Finset.prod_pos fun i _ => lt_min zero_lt_one ?_
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hd i).symm)
  refine ⟨δ₁ * (1 / 2), by positivity, fun n => ?_⟩
  have htail_sum : ∑ i ∈ Finset.Ico N n, ‖d‖ * ‖q‖ ^ i ≤ 1 / 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hrew : ∑ k ∈ Finset.range (n - N), ‖d‖ * ‖q‖ ^ (N + k) =
        ‖d‖ * ‖q‖ ^ N * ∑ k ∈ Finset.range (n - N), ‖q‖ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add, mul_assoc]
    rw [hrew]
    calc ‖d‖ * ‖q‖ ^ N * ∑ k ∈ Finset.range (n - N), ‖q‖ ^ k
        ≤ ‖d‖ * ‖q‖ ^ N * (1 - ‖q‖)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ k ∈ Finset.range (n - N), ‖q‖ ^ k
              ≤ ∑' k : ℕ, ‖q‖ ^ k :=
                (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum
                  (Finset.range (n - N)) (fun k _ => pow_nonneg (norm_nonneg q) k)
            _ = (1 - ‖q‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg q) hq
      _ ≤ 1 / 2 := hN.le
  have htail_prod : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.Ico N n, ‖1 - d * q ^ i‖ := by
    have hle1 : ∀ i ∈ Finset.Ico N n, ‖d‖ * ‖q‖ ^ i ≤ 1 := fun i hi => by
      have hsingle : ‖d‖ * ‖q‖ ^ i ≤ ∑ j ∈ Finset.Ico N n, ‖d‖ * ‖q‖ ^ j :=
        Finset.single_le_sum (f := fun j => ‖d‖ * ‖q‖ ^ j) (fun j _ => by positivity) hi
      linarith
    calc (1 / 2 : ℝ)
        ≤ 1 - ∑ i ∈ Finset.Ico N n, ‖d‖ * ‖q‖ ^ i := by linarith
      _ ≤ ∏ i ∈ Finset.Ico N n, (1 - ‖d‖ * ‖q‖ ^ i) :=
          one_sub_sum_le_prod_one_sub (fun _ _ => by positivity) hle1
      _ ≤ ∏ i ∈ Finset.Ico N n, ‖1 - d * q ^ i‖ := by
          refine Finset.prod_le_prod (fun i hi => sub_nonneg.mpr (hle1 i hi)) fun i _ => ?_
          simpa [norm_mul, norm_pow] using norm_sub_norm_le (1 : ℂ) (d * q ^ i)
  have hhead : δ₁ ≤ ∏ i ∈ Finset.range (min n N), ‖1 - d * q ^ i‖ := by
    have hsplit : δ₁ = (∏ i ∈ Finset.range (min n N), min 1 ‖1 - d * q ^ i‖) *
        (∏ i ∈ Finset.Ico (min n N) N, min 1 ‖1 - d * q ^ i‖) :=
      (Finset.prod_range_mul_prod_Ico _ (Nat.min_le_right n N)).symm
    rw [hsplit]
    calc (∏ i ∈ Finset.range (min n N), min 1 ‖1 - d * q ^ i‖) *
          (∏ i ∈ Finset.Ico (min n N) N, min 1 ‖1 - d * q ^ i‖)
        ≤ (∏ i ∈ Finset.range (min n N), ‖1 - d * q ^ i‖) * 1 := by
          refine mul_le_mul ?_ ?_ ?_ ?_
          · exact Finset.prod_le_prod (fun _ _ => le_min zero_le_one (norm_nonneg _))
              (fun _ _ => min_le_right _ _)
          · exact Finset.prod_le_one (fun _ _ => le_min zero_le_one (norm_nonneg _))
              (fun _ _ => min_le_left _ _)
          · exact Finset.prod_nonneg fun _ _ => le_min zero_le_one (norm_nonneg _)
          · exact Finset.prod_nonneg fun _ _ => norm_nonneg _
      _ = ∏ i ∈ Finset.range (min n N), ‖1 - d * q ^ i‖ := mul_one _
  have hprod_eq : ‖qPoch d q n‖ =
      (∏ i ∈ Finset.range (min n N), ‖1 - d * q ^ i‖) *
      (∏ i ∈ Finset.Ico N n, ‖1 - d * q ^ i‖) := by
    simp only [qPoch, norm_prod]
    rcases le_total n N with h | h
    · rw [Nat.min_eq_left h, Finset.Ico_eq_empty_of_le h, Finset.prod_empty, mul_one]
    · rw [Nat.min_eq_right h, Finset.prod_range_mul_prod_Ico _ h]
  rw [hprod_eq]
  exact mul_le_mul hhead htail_prod (by positivity)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

private noncomputable def phiIter (a b c q : ℂ) : ℕ → ℂ → ℂ
  | 0, z => phi21 a b c q z
  | k + 1, z =>
      ((1 + c / q - (a + b) * z) * phiIter a b c q k (q * z) +
        (a * b * z - c / q) * phiIter a b c q k (q ^ 2 * z)) / (1 - z)

theorem OMA.solution : type_of% @OMA.S_mo_267841.main := by
  intro a b c q hq0 hq1 hc
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hqpow : ∀ i : ℕ, q * q ^ i ≠ 1 := fun i hi => by
    have hnorm : ‖q * q ^ i‖ = 1 := by rw [hi, norm_one]
    have hlt : ‖q * q ^ i‖ < 1 := by
      rw [norm_mul, norm_pow, ← pow_succ']
      exact pow_lt_one₀ (norm_nonneg q) hq1 (Nat.succ_ne_zero i)
    linarith
  let u : ℕ → ℂ := fun n => qPoch a q n * qPoch b q n / (qPoch c q n * qPoch q q n)
  -- Step 1: Uniform bound on coefficients `u n`
  obtain ⟨δc, hδc_pos, hδc⟩ := exists_pos_le_norm_qPoch c q hq1 hc
  obtain ⟨δq, hδq_pos, hδq⟩ := exists_pos_le_norm_qPoch q q hq1 hqpow
  let M : ℝ := Real.exp (‖a‖ * (1 - ‖q‖)⁻¹) * Real.exp (‖b‖ * (1 - ‖q‖)⁻¹) / (δc * δq)
  have hM : ∀ n : ℕ, ‖u n‖ ≤ M := fun n => by
    simp only [u, norm_div, norm_mul]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (norm_qPoch_le a q hq1 n) (norm_qPoch_le b q hq1 n) (norm_nonneg _) (by positivity))
      (by positivity)
      (mul_le_mul (hδc n) (hδq n) hδq_pos.le (norm_nonneg _))
  -- Step 2: Analyticity (hence meromorphicity) of `phi21 a b c q` on `{z | ‖z‖ < 1}`
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ u
  have hrad : (1 : ENNReal) ≤ p.radius :=
    p.le_radius_of_bound M (r := 1) fun n => by
      simpa [p, FormalMultilinearSeries.ofScalars_norm] using hM n
  have hpsum : p.sum = phi21 a b c q := by
    ext z
    simpa [p, phi21, u, smul_eq_mul, FormalMultilinearSeries.ofScalarsSum] using
      FormalMultilinearSeries.ofScalars_sum_eq u z
  have hfp : HasFPowerSeriesOnBall (phi21 a b c q) p 0 1 :=
    hpsum ▸ (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)).mono zero_lt_one hrad
  have hmero0 : ∀ z : ℂ, ‖z‖ < 1 → MeromorphicAt (phi21 a b c q) z := fun z hz => by
    have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hz
    exact (hfp.analyticAt_of_mem hmem).meromorphicAt
  -- Step 3: Exact `q`-difference recurrence for `phi21 a b c q` on `{z | ‖z‖ < 1}`
  have hsumm : ∀ w : ℂ, ‖w‖ < 1 → Summable (fun n : ℕ => u n * w ^ n) := fun w hw => by
    refine Summable.of_norm_bounded (g := fun n => M * ‖w‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left M) fun n => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (norm_nonneg w) n)
  have hshift : ∀ w : ℂ, ‖w‖ < 1 →
      ∑' n : ℕ, u (n + 1) * w ^ (n + 1) = phi21 a b c q w - 1 := fun w hw => by
    have h0 := (hsumm w hw).tsum_eq_zero_add
    have hu0 : u 0 = 1 := by simp [u, qPoch]
    have hphi : phi21 a b c q w = ∑' n : ℕ, u n * w ^ n := rfl
    rw [← hphi, hu0, pow_zero, mul_one] at h0
    exact eq_sub_of_add_eq' h0.symm
  have hrec0 : ∀ z : ℂ, ‖z‖ < 1 → phiIter a b c q 1 z = phiIter a b c q 0 z := fun z hz => by
    have hqz : ‖q * z‖ < 1 := by
      rw [norm_mul]
      nlinarith [norm_nonneg q, norm_nonneg z]
    have hq2z : ‖q ^ 2 * z‖ < 1 := by
      rw [norm_mul, norm_pow]
      nlinarith [norm_nonneg q, norm_nonneg z, sq_nonneg ‖q‖]
    have hpt : ∀ n : ℕ,
        u (n + 1) * z ^ (n + 1)
          - (1 + c / q) * (u (n + 1) * (q * z) ^ (n + 1))
          + (c / q) * (u (n + 1) * (q ^ 2 * z) ^ (n + 1)) =
        z * (u n * z ^ n)
          - (a + b) * z * (u n * (q * z) ^ n)
          + a * b * z * (u n * (q ^ 2 * z) ^ n) := fun n => by
      have hcn : qPoch c q n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδc_pos (hδc n))
      have hqn : qPoch q q n ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδq_pos (hδq n))
      have h1c : 1 - c * q ^ n ≠ 0 := sub_ne_zero.mpr (hc n).symm
      have h1q : 1 - q * q ^ n ≠ 0 := sub_ne_zero.mpr (hqpow n).symm
      have hstep : u (n + 1) * (1 - c * q ^ n) * (1 - q * q ^ n) =
          u n * (1 - a * q ^ n) * (1 - b * q ^ n) := by
        have hqp : ∀ x : ℂ, qPoch x q (n + 1) = qPoch x q n * (1 - x * q ^ n) :=
          fun x => Finset.prod_range_succ _ n
        simp only [u, hqp]
        have hd1 : qPoch c q n * (1 - c * q ^ n) * (qPoch q q n * (1 - q * q ^ n)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hcn h1c) (mul_ne_zero hqn h1q)
        have hd2 : qPoch c q n * qPoch q q n ≠ 0 := mul_ne_zero hcn hqn
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_eq_div_iff hd1 hd2]
        ring
      have hL : u (n + 1) * z ^ (n + 1)
          - (1 + c / q) * (u (n + 1) * (q * z) ^ (n + 1))
          + (c / q) * (u (n + 1) * (q ^ 2 * z) ^ (n + 1)) =
          u (n + 1) * (1 - c * q ^ n) * (1 - q * q ^ n) * z ^ (n + 1) := by
        field_simp [hqne]
        ring
      have hR : z * (u n * z ^ n)
          - (a + b) * z * (u n * (q * z) ^ n)
          + a * b * z * (u n * (q ^ 2 * z) ^ n) =
          u n * (1 - a * q ^ n) * (1 - b * q ^ n) * z ^ (n + 1) := by
        ring
      rw [hL, hR, hstep]
    have hhas : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n : ℕ => u n * w ^ n) (phi21 a b c q w) :=
      fun w hw => (hsumm w hw).hasSum
    have hhas1 : ∀ w : ℂ, ‖w‖ < 1 →
        HasSum (fun n : ℕ => u (n + 1) * w ^ (n + 1)) (phi21 a b c q w - 1) :=
      fun w hw => hshift w hw ▸ ((summable_nat_add_iff 1).mpr (hsumm w hw)).hasSum
    have hL_has :=
      ((hhas1 z hz).sub ((hhas1 (q * z) hqz).mul_left (1 + c / q))).add
        ((hhas1 (q ^ 2 * z) hq2z).mul_left (c / q))
    have hR_has :=
      (((hhas z hz).mul_left z).sub ((hhas (q * z) hqz).mul_left ((a + b) * z))).add
        ((hhas (q ^ 2 * z) hq2z).mul_left (a * b * z))
    have htsum : (phi21 a b c q z - 1) - (1 + c / q) * (phi21 a b c q (q * z) - 1) +
        (c / q) * (phi21 a b c q (q ^ 2 * z) - 1) =
        z * phi21 a b c q z - (a + b) * z * phi21 a b c q (q * z) +
        a * b * z * phi21 a b c q (q ^ 2 * z) :=
      (funext hpt ▸ hL_has).unique hR_has
    have h1z : 1 - z ≠ 0 := by
      intro h
      have hze : z = 1 := (sub_eq_zero.mp h).symm
      rw [hze, norm_one] at hz
      exact lt_irrefl 1 hz
    simp only [phiIter]
    rw [div_eq_iff h1z]
    linear_combination -htsum
  -- Step 4: Meromorphicity and agreement of `phiIter a b c q k` on `{z | ‖z‖ < (‖q‖⁻¹) ^ k}`
  have hscale : ∀ {k : ℕ} {z : ℂ}, ‖z‖ < (‖q‖⁻¹) ^ (k + 1) →
      ‖q * z‖ < (‖q‖⁻¹) ^ k ∧ ‖q ^ 2 * z‖ < (‖q‖⁻¹) ^ k := fun {k z} hz => by
    have h1 : ‖q * z‖ < (‖q‖⁻¹) ^ k := by
      calc ‖q * z‖ = ‖q‖ * ‖z‖ := norm_mul q z
        _ < ‖q‖ * (‖q‖⁻¹) ^ (k + 1) := mul_lt_mul_of_pos_left hz hq0
        _ = (‖q‖⁻¹) ^ k := by rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul]
    have h2 : ‖q ^ 2 * z‖ < (‖q‖⁻¹) ^ k := by
      calc ‖q ^ 2 * z‖ = ‖q‖ * ‖q * z‖ := by rw [sq, mul_assoc, norm_mul]
        _ ≤ 1 * ‖q * z‖ := mul_le_mul_of_nonneg_right hq1.le (norm_nonneg _)
        _ < (‖q‖⁻¹) ^ k := by simpa using h1
    exact ⟨h1, h2⟩
  have hmero : ∀ k : ℕ, ∀ z : ℂ, ‖z‖ < (‖q‖⁻¹) ^ k → MeromorphicAt (phiIter a b c q k) z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simpa [phiIter] using hmero0 z (by simpa using hz)
    | succ k ih =>
      intro z hz
      obtain ⟨h1, h2⟩ := hscale hz
      have hm1 : MeromorphicAt (fun w => phiIter a b c q k (q * w)) z :=
        (ih (q * z) h1).comp_analyticAt (by fun_prop : AnalyticAt ℂ (fun w => q * w) z)
      have hm2 : MeromorphicAt (fun w => phiIter a b c q k (q ^ 2 * w)) z :=
        (ih (q ^ 2 * z) h2).comp_analyticAt (by fun_prop : AnalyticAt ℂ (fun w => q ^ 2 * w) z)
      change MeromorphicAt
        (fun w => ((1 + c / q - (a + b) * w) * phiIter a b c q k (q * w) +
          (a * b * w - c / q) * phiIter a b c q k (q ^ 2 * w)) / (1 - w)) z
      fun_prop
  have hstep : ∀ k : ℕ, ∀ z : ℂ, ‖z‖ < (‖q‖⁻¹) ^ k →
      phiIter a b c q (k + 1) z = phiIter a b c q k z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      exact hrec0 z (by simpa using hz)
    | succ k ih =>
      intro z hz
      obtain ⟨h1, h2⟩ := hscale hz
      change ((1 + c / q - (a + b) * z) * phiIter a b c q (k + 1) (q * z) +
          (a * b * z - c / q) * phiIter a b c q (k + 1) (q ^ 2 * z)) / (1 - z) =
        ((1 + c / q - (a + b) * z) * phiIter a b c q k (q * z) +
          (a * b * z - c / q) * phiIter a b c q k (q ^ 2 * z)) / (1 - z)
      rw [ih (q * z) h1, ih (q ^ 2 * z) h2]
  have hqinv : 1 < ‖q‖⁻¹ := one_lt_inv₀ hq0 |>.mpr hq1
  have hagree : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ z : ℂ, ‖z‖ < (‖q‖⁻¹) ^ k₁ →
      phiIter a b c q k₂ z = phiIter a b c q k₁ z := by
    intro k₁ k₂ hle z hz
    induction k₂ with
    | zero =>
      have hk : k₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst hk; rfl
    | succ k₂ ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · have hle' : k₁ ≤ k₂ := Nat.lt_succ_iff.mp hlt
        have hz2 : ‖z‖ < (‖q‖⁻¹) ^ k₂ :=
          lt_of_lt_of_le hz (pow_le_pow_right₀ hqinv.le hle')
        rw [hstep k₂ z hz2, ih hle']
  -- Step 5: Glue into a globally meromorphic function `g`
  have hex : ∀ z : ℂ, ∃ k : ℕ, ‖z‖ < (‖q‖⁻¹) ^ k := fun z =>
    ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hqinv) (‖z‖ + 1)).exists).imp
      fun k hk => by linarith
  classical
  let idx : ℂ → ℕ := fun z => Nat.find (hex z)
  let g : ℂ → ℂ := fun z => phiIter a b c q (idx z) z
  refine ⟨g, fun z₀ => ?_, fun z hz => ?_⟩
  · obtain ⟨K, hK⟩ := hex z₀
    refine (hmero K z₀ hK).congr ?_
    have hopen : IsOpen {z : ℂ | ‖z‖ < (‖q‖⁻¹) ^ K} :=
      isOpen_lt continuous_norm continuous_const
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hK)] with z hz
    have hk_le : idx z ≤ K := Nat.find_min' (hex z) hz
    have hk_spec : ‖z‖ < (‖q‖⁻¹) ^ (idx z) := Nat.find_spec (hex z)
    exact hagree hk_le z hk_spec
  · have hk0 : idx z = 0 :=
      Nat.eq_zero_of_le_zero (Nat.find_min' (hex z) (by simpa using hz))
    change phiIter a b c q (idx z) z = phi21 a b c q z
    rw [hk0]
    rfl
