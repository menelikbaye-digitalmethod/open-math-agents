import OMAStatements.S_oeis_a320568

open Finset Filter Asymptotics
open scoped Topology BigOperators

namespace A320568

private def hit (d k : ℕ) : ℝ := if d ∣ k then (-1 : ℝ)^k else 0
private noncomputable def mean (d : ℕ) : ℝ := if 2 ∣ d then 1 / d else 0

/-- The signed count of multiples is a quotient for even divisors and a parity term for odd divisors. -/
private lemma hit_sum (d m : ℕ) (hd : 0 < d) :
    ∑ j ∈ range m, hit d (j+1) =
      if 2 ∣ d then (↑(m / d) : ℝ) else -(↑(m / d % 2) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    simp only [Nat.succ_div (a := m) (b := d), hit]
    by_cases h : d ∣ m + 1
    · simp only [h, if_true]
      obtain ⟨q, hq⟩ := h
      have hq' : (m+1)/d = q := by rw [hq, Nat.mul_div_cancel_left _ hd]
      have hm : m/d + 1 = q := by rw [← hq', Nat.succ_div (a := m) (b := d), if_pos ⟨q,hq⟩]
      rw [hq, pow_mul]
      by_cases he : 2 ∣ d
      · simp [he, Nat.cast_add,
          show (-1 : ℝ)^d = 1 from (neg_one_pow_eq_one_iff_even (by norm_num)).2 (even_iff_two_dvd.2 he)]
      · have hneg : (-1 : ℝ)^d = -1 := by
          simp [neg_one_pow_eq_ite, even_iff_two_dvd, he]
        simp only [he, if_false, hneg]
        rw [← hm]
        rw [neg_one_pow_eq_ite]
        split <;> rename_i ht
        all_goals simp only [Nat.even_iff] at ht
        · have h₁ : (m/d+1)%2 = 0 := by omega
          have h₂ : m/d%2 = 1 := by omega
          norm_num [h₁, h₂]
        · have h₁ : (m/d+1)%2 = 1 := by omega
          have h₂ : m/d%2 = 0 := by omega
          norm_num [h₁, h₂]
    · simp [h]

private lemma discrepancy (d m : ℕ) (hd : 0 < d) :
    |∑ j ∈ range m, (hit d (j+1) - mean d)| ≤ 1 := by
  rw [sum_sub_distrib, hit_sum d m hd, sum_const, card_range, nsmul_eq_mul]
  unfold mean
  split
  · simp only [mul_one_div]
    have he : (m : ℝ) = (m % d : ℕ) + (d : ℝ) * (m / d : ℕ) := by exact_mod_cast (Nat.mod_add_div m d).symm
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [he, add_div, mul_div_cancel_left₀ _ hd'.ne']
    rw [show ((m/d : ℕ) : ℝ) - ((m%d : ℕ) / (d : ℝ) + (m/d : ℕ)) = -((m%d : ℕ) / (d : ℝ)) by ring,
      abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hd']
    simpa only [one_mul, Nat.cast_le] using (Nat.mod_lt m hd).le
  · simp only [mul_zero, sub_zero, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact_mod_cast (show m/d%2 ≤ 1 by omega)

private noncomputable def weight (n j : ℕ) : ℝ := n.choose j / (2 : ℝ)^n

private lemma weight_nonneg (n j : ℕ) : 0 ≤ weight n j := by unfold weight; positivity

private lemma weight_sum (n : ℕ) : ∑ j ∈ range (n+1), weight n j = 1 := by
  unfold weight
  rw [← sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

/-- Binomial weights increase to the middle and then decrease, so their variation telescopes. -/
private lemma weight_variation (n : ℕ) :
    weight n n + ∑ j ∈ range n, |weight n (j+1) - weight n j| ≤ 2 * weight n (n/2) := by
  have hmid : n/2 ≤ n := Nat.div_le_self _ _
  have hlo : ∀ j ∈ Ico 0 (n/2), weight n j ≤ weight n (j+1) := by
    intro j hj
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_succ_of_lt_half_left (mem_Ico.mp hj).2
  have hhi : ∀ j ∈ Ico (n/2) n, weight n (j+1) ≤ weight n j := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_Ico.mp hj
    apply div_le_div_of_nonneg_right _ (by positivity)
    suffices h : n.choose (j+1) ≤ n.choose j by exact_mod_cast h
    by_cases h : n-j-1 < n/2
    · have h' := Nat.choose_le_succ_of_lt_half_left h
      rwa [show n-j-1 = n-(j+1) by omega, Nat.choose_symm (by omega : j+1 ≤ n),
        show n-(j+1)+1 = n-j by omega, Nat.choose_symm (by omega : j ≤ n)] at h'
    · have hh : n - j = j+1 := by omega
      exact (hh ▸ Nat.choose_symm (by omega : j ≤ n)).le
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le _) hmid]
  have h₁ : (∑ j ∈ Ico 0 (n/2), |weight n (j+1) - weight n j|) =
      weight n (n/2) - weight n 0 := by
    convert sum_Ico_sub (weight n) (Nat.zero_le (n/2)) using 1
    exact sum_congr rfl fun j hj => abs_of_nonneg (sub_nonneg.mpr (hlo j hj))
  have h₂ : (∑ j ∈ Ico (n/2) n, |weight n (j+1) - weight n j|) =
      -(weight n n - weight n (n/2)) := by
    rw [← sum_Ico_sub (weight n) hmid, ← sum_neg_distrib]
    exact sum_congr rfl fun j hj => abs_of_nonpos (sub_nonpos.mpr (hhi j hj))
  rw [h₁,h₂]
  linarith [weight_nonneg n 0]

private lemma central_bound (m : ℕ) :
    (weight (2*m) m)^2 * (m+1) ≤ 1 := by
  induction m with
  | zero => norm_num [weight]
  | succ m ih =>
    have hc : weight (2*(m+1)) (m+1) = (2*(m:ℝ)+1)/(2*(m+1)) * weight (2*m) m := by
      have h := congrArg ((↑) : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ m)
      push_cast at h
      simp only [Nat.centralBinom_eq_two_mul_choose] at h
      unfold weight
      rw [show 2*(m+1) = 2*m+2 by omega, pow_add]
      have he : (2*m+2).choose (m+1) = (2*(m+1)).choose (m+1) := by congr 1
      rw [he]
      field_simp
      linarith
    simp only [Nat.cast_succ]
    rw [hc]
    calc
      _ ≤ (weight (2*m) m)^2 * (m+1) := by
        rw [mul_pow, mul_assoc]
        have h : ((2*(m:ℝ)+1)/(2*(m+1)))^2 * (m+1+1) ≤ m+1 := by
          rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        calc
          _ = (weight (2*m) m)^2 * (((2*(m:ℝ)+1)/(2*(m+1)))^2 * (m+1+1)) := by ring
          _ ≤ _ := by gcongr
      _ ≤ 1 := ih

private lemma middle_bound (n : ℕ) :
    (weight n (n/2))^2 * ((n:ℝ)+1) ≤ 2 := by
  let m := n/2
  have hm : n/2 = m := rfl
  have hx : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
  have hw : weight n m ≤ weight (2*m) m := by
    rcases hx with hn|hn
    · rw [hn]
    · rw [hn]
      cases m with
      | zero => norm_num [weight]
      | succ k =>
        unfold weight
        rw [pow_succ]
        rw [Nat.choose_succ_succ, Nat.cast_add]
        have h : ((2*(k+1)).choose k : ℝ) ≤ (2*(k+1)).choose (k+1) := by
          exact_mod_cast Nat.choose_le_centralBinom k (k+1)
        have hp : (0:ℝ) < 2^(2*(k+1)) := by positivity
        apply (div_le_iff₀ (by positivity)).2
        rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
        linarith
  have hn : (n:ℝ)+1 ≤ 2*((m:ℝ)+1) := by exact_mod_cast (show n+1 ≤ 2*(m+1) by omega)
  rw [hm]
  calc
    _ ≤ (weight (2*m) m)^2 * (2*((m:ℝ)+1)) := by (gcongr; apply weight_nonneg)
    _ = 2 * ((weight (2*m) m)^2 * (m+1)) := by ring
    _ ≤ 2 := by linarith [central_bound m]


private lemma weighted_discrepancy (n d : ℕ) (hd : 0 < d) :
    |(∑ j ∈ range (n+1), weight n j * hit d (j+1)) - mean d| ≤
      2 * weight n (n/2) := by
  let g := fun j : ℕ => hit d (j+1) - mean d
  have he : (∑ j ∈ range (n+1), weight n j * hit d (j+1)) - mean d =
      ∑ j ∈ range (n+1), weight n j * g j := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, weight_sum, one_mul]
  rw [he]
  have hb := sum_range_by_parts (weight n) g (n+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at hb
  rw [hb]
  refine (abs_sub _ _).trans (le_trans (add_le_add ?_ ?_) (weight_variation n))
  · rw [abs_mul, abs_of_nonneg (weight_nonneg _ _)]
    exact mul_le_of_le_one_right (weight_nonneg _ _) (discrepancy d _ hd)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (discrepancy d _ hd)

private noncomputable def partialMean (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ * mean d

private lemma partialMean_eq (n : ℕ) :
    partialMean n = (1/4 : ℝ) * ∑ d ∈ range (n/2+1), 1 / (d : ℝ)^2 := by
  induction n with
  | zero => norm_num [partialMean]
  | succ n ih =>
    have hn : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext d
      simp only [mem_Icc, mem_insert]
      omega
    unfold partialMean at *
    rw [hn, sum_insert (by simp), ih, Nat.succ_div]
    by_cases h : 2 ∣ n+1
    · simp only [h, if_true, mean, sum_range_succ (n := n/2+1)]
      have he : (n:ℝ)+1 = 2*((n/2 : ℕ)+1 : ℝ) := by
        exact_mod_cast (show n+1 = 2*(n/2+1) by omega)
      push_cast
      rw [he]
      have hp : (0:ℝ) < (n/2 : ℕ)+1 := by positivity
      field_simp
      all_goals ring
    · simp [mean, h]

private lemma partialMean_limit :
    Tendsto (fun n : ℕ => partialMean (n+1)) atTop (𝓝 (Real.pi^2/24)) := by
  have ht : Tendsto (fun n : ℕ => (n+1)/2+1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun m => ⟨2*m, fun n hn => ?_⟩
    omega
  have hz := (hasSum_zeta_two.tendsto_sum_nat.comp ht).const_mul (1/4 : ℝ)
  convert hz using 1
  · ext n
    exact partialMean_eq (n+1)
  · ring_nf

private lemma sigma_recip (k N : ℕ) (hk : 0 < k) (hN : k ≤ N) :
    (ArithmeticFunction.sigma 1 k : ℝ) =
      (k : ℝ) * ∑ d ∈ Icc 1 N, if d ∣ k then (d : ℝ)⁻¹ else 0 := by
  rw [ArithmeticFunction.sigma_apply, Nat.cast_sum, ← Nat.sum_div_divisors]
  simp only [pow_one, mul_sum, ← sum_filter]
  have he : (Icc 1 N).filter (· ∣ k) = k.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hk.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hk,
      (Nat.le_of_dvd hk h.1).trans hN⟩,h.1⟩⟩
  rw [he]
  refine sum_congr rfl fun d hd => ?_
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hpos := Nat.pos_of_mem_divisors hd
  have hmul : (d:ℝ) * (k/d : ℕ) = k := by exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [← div_eq_mul_inv, eq_div_iff (by positivity)]
  linarith only [hmul]


private noncomputable def average (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (n+1), (d : ℝ)⁻¹ * ∑ j ∈ range (n+1), weight n j * hit d (j+1)

private lemma a_identity (n : ℕ) :
    (OMA.S_oeis_a320568.a (n+1) : ℝ) =
      (-1:ℝ)^(n+1) * (n+1) * 2^n * average n := by
  unfold OMA.S_oeis_a320568.a average
  push_cast
  rw [← Ico_add_one_right_eq_Icc, ← sum_Ico_add'
    (fun k : ℕ => (-1 : ℝ) ^ (n+1-k) * ((n+1).choose k : ℝ) *
      (ArithmeticFunction.sigma 1 k : ℝ)) 0 (n+1) 1]
  simp only [← range_eq_Ico]
  rw [Ico_add_one_right_eq_Icc]
  simp_rw [mul_sum]
  rw [sum_comm (s := Icc 1 (n+1))]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simpa using hj
  rw [sigma_recip (j+1) (n+1) (by omega) (by omega)]
  simp_rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : d ∣ j+1
  · rw [if_pos h, hit, if_pos h]
    have hc : (↑((n+1).choose (j+1)) : ℝ) * (↑j+1) = (↑n+1) * ↑(n.choose j) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
    have hs : (-1:ℝ)^(n+1-(j+1)) = (-1:ℝ)^(n+1) * (-1:ℝ)^(j+1) := by
      calc
        _ = (-1:ℝ)^(n+1-(j+1)) * ((-1:ℝ)^(j+1))^2 := by
          rw [← pow_mul, mul_comm (j+1) 2, pow_mul]
          norm_num
        _ = _ := by
          rw [pow_two, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : j+1 ≤ n+1)]
    unfold weight
    rw [hs]
    push_cast
    rw [show (-1:ℝ)^(n+1) * (-1:ℝ)^(j+1) * ↑((n+1).choose (j+1)) * ((↑j+1) * (↑d)⁻¹) =
      (-1:ℝ)^(n+1) * (-1:ℝ)^(j+1) * (↑((n+1).choose (j+1)) * (↑j+1)) * (↑d)⁻¹ by ring, hc]
    field_simp
  · simp [h, hit]

/-- Summing the individual discrepancies costs at most a harmonic factor. -/
private lemma average_error (n : ℕ) :
    |average n - partialMean (n+1)| ≤
      2 * weight n (n/2) * (1 + Real.log (n+1)) := by
  unfold average partialMean
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ Icc 1 (n+1), (d : ℝ)⁻¹ * (2 * weight n (n/2)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left (weighted_discrepancy n d (mem_Icc.mp hd).1) (by positivity)
    _ = 2 * weight n (n/2) * (harmonic (n+1) : ℝ) := by
      rw [← sum_mul, harmonic_eq_sum_Icc, Rat.cast_sum]
      simp [mul_comm]
    _ ≤ _ := by
      gcongr
      · exact mul_nonneg (by norm_num) (weight_nonneg _ _)
      · simpa only [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (n+1)

private lemma average_limit : Tendsto average atTop (𝓝 (Real.pi^2/24)) := by
  have hw (n : ℕ) : weight n (n/2) ≤ 2 / Real.sqrt ((n:ℝ)+1) := by
    have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
    rw [le_div_iff₀ (Real.sqrt_pos.2 hp)]
    have h := middle_bound n
    have hs := Real.sq_sqrt hp.le
    nlinarith [sq_nonneg (weight n (n/2)), mul_nonneg (weight_nonneg n (n/2)) (Real.sqrt_nonneg ((n:ℝ)+1)),
      show (weight n (n/2) * Real.sqrt ((n:ℝ)+1))^2 ≤ 2 by rw [mul_pow, hs]; exact h]
  have hb (n : ℕ) : |average n - partialMean (n+1)| ≤
      4 * ((1 + Real.log (n+1)) / Real.sqrt ((n:ℝ)+1)) := by
    refine (average_error n).trans ?_
    have hl : 0 ≤ 1 + Real.log ((n:ℝ)+1) := by
      linarith [Real.log_nonneg (show (1:ℝ) ≤ n+1 by linarith [Nat.cast_nonneg (α := ℝ) n])]
    calc
      _ ≤ 2 * (2 / Real.sqrt ((n:ℝ)+1)) * (1 + Real.log (n+1)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw n) (by norm_num)) hl
      _ = _ := by ring
  have hx : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hone : Tendsto (fun x : ℝ => 1 / Real.sqrt x) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  have ht : Tendsto (fun n : ℕ => 4 * ((1 + Real.log (n+1)) / Real.sqrt ((n:ℝ)+1)))
      atTop (𝓝 0) := by
    have hh := ((hone.add (show Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) by
      simpa only [Real.sqrt_eq_rpow] using hlog)).comp hx).const_mul (4:ℝ)
    simpa only [← add_div, add_zero, mul_zero, Function.comp_def] using hh
  have he : Tendsto (fun n => average n - partialMean (n+1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hb) ht
  simpa only [sub_add_cancel, zero_add] using he.add partialMean_limit

end A320568

open A320568 in
theorem OMA.solution : type_of% @OMA.S_oeis_a320568.main := by
  apply (isEquivalent_iff_tendsto_one ?_).2
  · apply (tendsto_add_atTop_iff_nat 1).1
    have ht := average_limit.const_mul (24 / Real.pi^2)
    have hp := Real.pi_pos.ne'
    have hlim : 24 / Real.pi^2 * (Real.pi^2/24) = 1 := by field_simp
    rw [hlim] at ht
    refine ht.congr fun n => ?_
    dsimp
    rw [a_identity, pow_succ (2:ℝ) n]
    push_cast
    have hs : (-1:ℝ)^(n+1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hn : (↑n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    all_goals ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    dsimp
    have hp := Real.pi_pos.ne'
    have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    positivity
