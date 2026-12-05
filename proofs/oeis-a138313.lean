import OMAStatements.S_oeis_a138313

open OMA.S_oeis_a138313 Finset Filter Topology

namespace A138313

-- Sieve the harmonic weight one prime at a time.
noncomputable def factor (q n : ℕ) : ℝ :=
  if q.Prime ∧ q ∣ n then
    if q * q ∣ n then 0 else (q : ℝ) / (q - 1) else 1

noncomputable def weight (k n : ℕ) : ℝ :=
  (∏ q ∈ range k, factor q n) / n

noncomputable def total (k n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 n, weight k m

noncomputable def coef (p : ℕ) : ℝ :=
  if p.Prime then 1 / ((p : ℝ) * (p - 1)) else 0

lemma coef_nonneg (p : ℕ) : 0 ≤ coef p := by
  unfold coef
  split_ifs with h
  · have : (2 : ℝ) ≤ p := by exact_mod_cast h.two_le
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  · rfl

lemma weight_prime_mul {k p : ℕ} (hp : p.Prime) (hk : k ≤ p) (m : ℕ) :
    weight k (p * m) = weight k m / p := by
  have he : ∀ q ∈ range k, factor q (p*m) = factor q m := by
    intro q hq
    by_cases h : q.Prime
    · have hne : q ≠ p := by have := mem_range.mp hq; omega
      have hc : q.Coprime p := (Nat.coprime_primes h hp).mpr hne
      have h1 : q ∣ p*m ↔ q ∣ m := ⟨hc.dvd_of_dvd_mul_left, fun hh => dvd_mul_of_dvd_right hh _⟩
      have h2 : q*q ∣ p*m ↔ q*q ∣ m :=
        ⟨(hc.mul_left hc).dvd_of_dvd_mul_left, fun hh => dvd_mul_of_dvd_right hh _⟩
      simp [factor, h, h1, h2]
    · simp [factor, h]
  simp only [weight, prod_congr rfl he, Nat.cast_mul]
  ring

-- The correction at p is the difference of two dilations, supported on
-- multiples of p and of p squared, respectively.
lemma weight_step (p m : ℕ) :
    weight (p+1) m = weight p m + coef p *
      ((if p ∣ m then weight p (m / p) else 0) -
       (if p*p ∣ m then weight p (m / (p*p)) else 0)) := by
  have he : weight (p+1) m = weight p m * factor p m := by
    simp [weight, prod_range_succ]; ring
  rw [he]
  by_cases hp : p.Prime
  · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hm (d : ℕ) (h : p ∣ d) : weight p (d/p) = weight p d * p := by
      have ht := weight_prime_mul hp le_rfl (d/p)
      rw [Nat.mul_div_cancel' h] at ht
      exact (eq_div_iff h0).mp ht |>.symm
    by_cases hs : p*p ∣ m
    · obtain ⟨a, rfl⟩ := hs
      have hd : p ∣ p*p*a := dvd_mul_of_dvd_left (dvd_mul_right p p) _
      have hp0 := hp.pos
      simp only [factor, hp, hd, and_self, dvd_mul_right, if_true, mul_zero, coef,
        hm _ hd, Nat.mul_div_cancel_left a (Nat.mul_pos hp0 hp0)]
      rw [mul_assoc p p a, weight_prime_mul hp le_rfl, weight_prime_mul hp le_rfl]
      field_simp
      ring
    · by_cases hd : p ∣ m
      · simp [factor, coef, hp, hs, hd, hm _ hd]
        field_simp
        ring
      · simp [factor, coef, hp, hs, hd]
  · simp [factor, coef, hp]

lemma sum_dilated (f : ℕ → ℝ) (d n : ℕ) (hd : 0 < d) :
    (∑ m ∈ Icc 1 n, if d ∣ m then f (m/d) else 0) = ∑ j ∈ Icc 1 (n/d), f j := by
  classical
  rw [← sum_filter]
  apply sum_bij' (fun m _ => m/d) (fun j _ => d*j)
  · intro m hm
    obtain ⟨hm, h⟩ := mem_filter.mp hm
    obtain ⟨j, rfl⟩ := h
    simp only [Nat.mul_div_cancel_left _ hd]
    rw [mem_Icc] at hm ⊢
    exact ⟨by by_contra! hj; simp [show j = 0 by omega] at hm,
      (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hm.2)⟩
  · intro j hj
    rw [mem_Icc] at hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hj.1,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hj.2⟩, dvd_mul_right ..⟩
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro j _
    exact Nat.mul_div_cancel_left _ hd
  · intros
    rfl

lemma total_step (p n : ℕ) :
    total (p+1) n = total p n + coef p * (total p (n/p) - total p (n/(p*p))) := by
  unfold total
  simp_rw [weight_step p, sum_add_distrib, ← mul_sum, sum_sub_distrib]
  by_cases hp : p.Prime
  · rw [sum_dilated _ _ _ hp.pos, sum_dilated _ _ _ (Nat.mul_pos hp.pos hp.pos)]
  · simp [coef, hp]

lemma total_zero (n : ℕ) : total 0 n = H n := by simp [total, H, weight]

lemma weight_full {k n : ℕ} (hn : 0 < n) (hk : n < k) :
    weight k n = if Squarefree n then 1 / (n.totient : ℝ) else 0 := by
  classical
  have hsub : n.primeFactors ⊆ range k := fun p hp =>
    mem_range.mpr ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).trans_lt hk)
  have he : (∏ q ∈ range k, factor q n) = ∏ q ∈ n.primeFactors, factor q n :=
    (prod_subset hsub (by
      intro q hq h
      exact if_neg (fun hh => h (Nat.mem_primeFactors.mpr ⟨hh.1, hh.2, hn.ne'⟩)))).symm
  rw [weight, he]
  by_cases hs : Squarefree n
  · have hf (q : ℕ) (hq : q ∈ n.primeFactors) : factor q n = (q : ℝ) / (q-1) := by
      obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hq
      simp [factor, h1, h2, Nat.squarefree_iff_prime_squarefree.mp hs _ h1]
    rw [if_pos hs, prod_congr rfl hf, prod_div_distrib]
    have ht := congrArg (fun m : ℕ => (m : ℝ)) (Nat.totient_mul_prod_primeFactors n)
    simp only [Nat.cast_mul, Nat.cast_prod] at ht
    have he' : (∏ q ∈ n.primeFactors, ((q-1 : ℕ) : ℝ)) = ∏ q ∈ n.primeFactors, ((q : ℝ)-1) :=
      prod_congr rfl (fun q hq => Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).one_le |>.trans (by simp))
    rw [he'] at ht
    have ht0 : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hn).ne'
    have hpr : (∏ q ∈ n.primeFactors, ((q : ℝ)-1)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro q hq
      have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
      linarith
    field_simp
    linarith only [ht]
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨q,hq,hd⟩ := hs
    have hqn : q ∣ n := dvd_trans (dvd_mul_right q q) hd
    have hf : factor q n = 0 := by simp [factor, hq, hd, hqn]
    rw [prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn.ne'⟩) hf, zero_div,
      if_neg (fun h => Nat.squarefree_iff_prime_squarefree.mp h q hq hd)]

lemma total_full {k n : ℕ} (hk : n < k) : total k n = F n := by
  apply sum_congr rfl
  intro i hi
  exact weight_full (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans_lt hk)

lemma H_eq (n : ℕ) : H n = (harmonic n : ℝ) := by
  simp [H, harmonic_eq_sum_Icc, one_div]

lemma H_mono : Monotone H := by
  intro a b h
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
  intros
  positivity

-- Each finite sieve has the same limiting mass on (n/p, n] as the harmonic sum.
noncomputable def gap (k p n : ℕ) : ℝ := total k n - total k (n / p)

lemma gap_zero_bound {p : ℕ} (hp : 0 < p) (n : ℕ) :
    |gap 0 p n| ≤ 1 + Real.log p := by
  rw [gap, total_zero, total_zero, abs_of_nonneg (sub_nonneg.mpr (H_mono (Nat.div_le_self ..)))]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (show 0 ≤ 1 + Real.log p by
      have := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp)
      linarith)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hl := log_le_harmonic_floor ((n : ℝ) / p) (by positivity)
    rw [Real.log_div hn'.ne' hp'.ne', Nat.floor_div_natCast, Nat.floor_natCast] at hl
    rw [H_eq, H_eq]
    linarith [harmonic_le_one_add_log n]

lemma gap_zero_limit {p : ℕ} (hp : 0 < p) :
    Tendsto (gap 0 p) atTop (𝓝 (Real.log p)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hd := Nat.tendsto_div_const_atTop hp.ne'
  have hfloor (n : ℕ) : ⌊(n : ℝ) / p⌋₊ = n/p := by simp [Nat.floor_div_natCast]
  have hl : Tendsto (fun n : ℕ => (harmonic (n/p) : ℝ) - Real.log ((n : ℝ)/p))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (Real.tendsto_harmonic_sub_log_add_one.comp hd) (Real.tendsto_harmonic_sub_log.comp hd)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply sub_le_sub_left
      apply Real.log_le_log (div_pos (by exact_mod_cast hn) hp')
      simpa only [hfloor] using (Nat.lt_floor_add_one ((n : ℝ)/p)).le
    · filter_upwards [eventually_ge_atTop p] with n hn
      apply sub_le_sub_left
      apply Real.log_le_log
      · exact_mod_cast Nat.div_pos hn hp
      · simpa only [hfloor] using Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hp'.le)
  have h := (Real.tendsto_harmonic_sub_log.sub hl).add_const (Real.log p)
  rw [sub_self, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [gap, total_zero, H_eq, Real.log_div hn'.ne' hp'.ne']
  ring

lemma gap_step (k p n : ℕ) :
    gap (k+1) p n = gap k p n + coef k * (gap k p (n/k) - gap k p (n/(k*k))) := by
  unfold gap
  rw [total_step k, total_step k]
  simp only [Nat.div_div_eq_div_mul]
  rw [mul_comm p k, mul_comm p (k*k)]
  ring

lemma gap_limit (k : ℕ) {p : ℕ} (hp : 0 < p) :
    Tendsto (gap k p) atTop (𝓝 (Real.log p)) := by
  induction k with
  | zero => exact gap_zero_limit hp
  | succ k ih =>
    by_cases hk : k.Prime
    · have h := ih.add (((ih.comp (Nat.tendsto_div_const_atTop hk.ne_zero)).sub
          (ih.comp (Nat.tendsto_div_const_atTop (Nat.mul_ne_zero hk.ne_zero hk.ne_zero)))).const_mul
          (coef k))
      simpa only [sub_self, mul_zero, add_zero, Function.comp_def, ← gap_step] using h
    · simpa only [funext (gap_step k p), coef, if_neg hk, zero_mul, add_zero] using ih

-- Bound the growth of the interval mass through all preceding sieve steps.
noncomputable def amplification (k : ℕ) : ℝ := ∏ j ∈ range k, (1 + 2 * coef j)

lemma gap_bound (k : ℕ) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    |gap k p n| ≤ amplification k * (1 + Real.log p) := by
  induction k generalizing n with
  | zero => simpa [amplification] using gap_zero_bound hp n
  | succ k ih =>
    have hc := coef_nonneg k
    rw [gap_step, amplification, prod_range_succ]
    change _ ≤ amplification k * (1 + 2 * coef k) * _
    calc
      _ ≤ |gap k p n| + coef k * (|gap k p (n/k)| + |gap k p (n/(k*k))|) := by
        grw [abs_add_le, abs_mul, abs_of_nonneg hc, abs_sub]
      _ ≤ _ := by
        calc
          _ ≤ amplification k * (1 + Real.log p) + coef k *
            (amplification k * (1 + Real.log p) + amplification k * (1 + Real.log p)) := by
              gcongr <;> apply ih
          _ = _ := by ring

noncomputable def major (p : ℕ) : ℝ := coef p * (1 + Real.log p)

lemma major_summable : Summable major := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-3/2 : ℝ) < -1)).mul_left 6
  apply hs.of_norm_bounded
  intro p
  by_cases hp : p.Prime
  · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h0 : (0 : ℝ) < p := by linarith
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hs1 := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ p) (by norm_num : (0 : ℝ) ≤ 1/2)
    have hlog := Real.log_le_rpow_div h0.le (by norm_num : (0 : ℝ) < 1/2)
    have hlog0 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ p)
    rw [Real.norm_eq_abs, major, abs_of_nonneg (mul_nonneg (coef_nonneg _) (by linarith)),
      coef, if_pos hp]
    change _ ≤ 6 * (p : ℝ) ^ (-3/2 : ℝ)
    rw [show (-3/2 : ℝ) = 1/2 - 2 by norm_num, Real.rpow_sub h0, Real.rpow_two]
    calc
      _ ≤ (1 / ((p : ℝ) * (p-1))) * (3 * (p : ℝ)^(1/2 : ℝ)) := by
        gcongr
        linarith
      _ ≤ _ := by
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ (p : ℝ)^(1/2 : ℝ) by positivity),
          mul_nonneg (mul_nonneg (sub_nonneg.mpr h2) h0.le) (show 0 ≤ (p : ℝ)^(1/2 : ℝ) by positivity)]
  · simp only [major, coef, if_neg hp, zero_mul, norm_zero]
    positivity

lemma coef_summable : Summable coef := by
  apply major_summable.of_norm_bounded
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (coef_nonneg _), major]
  by_cases hp : p.Prime
  · have h := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le)
    nlinarith [mul_nonneg (coef_nonneg p) h]
  · simp [coef, hp]

noncomputable def cap : ℝ := Real.exp (∑' p, 2 * coef p)

lemma amplification_le (k : ℕ) : amplification k ≤ cap := by
  apply (Real.prod_one_add_le_exp_sum _ (fun j => mul_nonneg (by norm_num) (coef_nonneg j))).trans
  apply Real.exp_le_exp.mpr
  exact (coef_summable.mul_left 2).sum_le_tsum _ (fun j _ => mul_nonneg (by norm_num) (coef_nonneg j))

noncomputable def gain (n p : ℕ) : ℝ := total (p+1) n - total p n

lemma gain_eq (n p : ℕ) : gain n p = coef p * gap p p (n/p) := by
  rw [gain, total_step, gap, Nat.div_div_eq_div_mul]
  ring

lemma gain_limit (p : ℕ) :
    Tendsto (fun n => gain n p) atTop (𝓝 (coef p * Real.log p)) := by
  by_cases hp : p.Prime
  · simpa only [gain_eq, Function.comp_def] using
      ((gap_limit p hp.pos).comp (Nat.tendsto_div_const_atTop hp.ne_zero)).const_mul (coef p)
  · simp only [gain_eq, coef, if_neg hp, zero_mul]
    exact tendsto_const_nhds

lemma gain_bound (n p : ℕ) : ‖gain n p‖ ≤ cap * major p := by
  by_cases hp : p.Prime
  · rw [gain_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (coef_nonneg _), major]
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le)
    calc
      _ ≤ coef p * (cap * (1 + Real.log p)) := by
        apply mul_le_mul_of_nonneg_left _ (coef_nonneg p)
        exact (gap_bound p hp.pos _).trans (mul_le_mul_of_nonneg_right (amplification_le _) (by linarith))
      _ = _ := by ring
  · simp [gain_eq, major, coef, hp]

-- At fixed n the corrections telescope and vanish beyond n.
lemma gain_sum (n : ℕ) : ∑' p, gain n p = F n - H n := by
  rw [tsum_eq_sum (s := range (n+1))]
  · exact (sum_range_sub (fun k => total k n) (n+1)).trans (by rw [total_full (by omega), total_zero])
  · intro p h
    have hpn : n < p := by simp only [mem_range] at h; omega
    simp [gain, total_full hpn, total_full (Nat.lt_succ_of_lt hpn)]

lemma prime_series : ∑' p, coef p * Real.log p = B3MinusGamma := by
  change _ = ∑' p : {q : ℕ // Nat.Prime q}, Real.log (p : ℝ) / ((p : ℝ) * (p - 1))
  refine Eq.trans ?_ (_root_.tsum_subtype {p : ℕ | p.Prime}
    (fun p : ℕ => Real.log p / ((p : ℝ) * (p - 1)))).symm
  apply tsum_congr
  intro p
  by_cases hp : p.Prime <;> simp [Set.indicator, hp, coef, div_eq_mul_inv, mul_comm]

end A138313

theorem OMA.solution : type_of% @OMA.S_oeis_a138313.main := by
  have h := tendsto_tsum_of_dominated_convergence (A138313.major_summable.mul_left A138313.cap)
    A138313.gain_limit (Eventually.of_forall A138313.gain_bound)
  simpa only [A138313.gain_sum, A138313.prime_series] using h
