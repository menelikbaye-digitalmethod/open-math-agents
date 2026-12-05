import OMAStatements.S_mo_407702

/-!
# Turán-Nazarov's lemma for algebraic polynomials (MathOverflow #407702)

Proves both parts of `OMA.S_mo_407702.main`:
1. The trigonometric exponent `2 * (n - 1)` fails for `P = X ^ (n - 1)` on `[0, 1]` with
   `E = [0, ε]` for small `ε > 0`.
2. The sharp algebraic `L²` Remez exponent `2 * n - 1` holds universally with constant `24`,
   proved by partitioning `E` into `2 * n - 1` equal-measure subintervals, sampling one node per
   even subinterval via the mean-value inequality, and applying Lagrange interpolation.
-/

open MeasureTheory

private lemma part1 (n : ℕ) (_hn : 2 ≤ n) (A : ℝ) (hA : 0 < A) :
    ∃ (E : Set ℝ), MeasurableSet E ∧ E ⊆ Set.Icc (0 : ℝ) 1 ∧
      0 < (volume E).toReal ∧
      ((A * 1 / (volume E).toReal) ^ (2 * (n - 1))) *
        ∫ t in E, ‖(Polynomial.X ^ (n - 1) : Polynomial ℂ).eval (t : ℂ)‖ ^ 2 <
        ∫ t in Set.Icc (0 : ℝ) 1,
          ‖(Polynomial.X ^ (n - 1) : Polynomial ℂ).eval (t : ℂ)‖ ^ 2 := by
  let k := 2 * (n - 1)
  have hAk : 0 < A ^ k := pow_pos hA k
  let ε : ℝ := min (1 / 2) ((2 * A ^ k)⁻¹)
  have hε_pos : 0 < ε := lt_min (by norm_num) (inv_pos.mpr (by positivity))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_inv : ε ≤ (2 * A ^ k)⁻¹ := min_le_right _ _
  refine ⟨Set.Icc 0 ε, measurableSet_Icc, Set.Icc_subset_Icc_right (by linarith), ?_, ?_⟩
  · simp [Real.volume_Icc, ENNReal.toReal_ofReal hε_pos.le, hε_pos]
  · have heval : ∀ t : ℝ, 0 ≤ t →
        ‖(Polynomial.X ^ (n - 1) : Polynomial ℂ).eval (t : ℂ)‖ ^ 2 = t ^ k := by
      intro t ht
      simp only [Polynomial.eval_pow, Polynomial.eval_X, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht]
      rw [← pow_mul, mul_comm (n - 1) 2]
    have hint : ∀ c : ℝ, 0 ≤ c →
        (∫ t in Set.Icc 0 c, ‖(Polynomial.X ^ (n - 1) : Polynomial ℂ).eval (t : ℂ)‖ ^ 2) =
          c ^ (k + 1) / (k + 1) := by
      intro c hc
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc]
      have hcongr : Set.EqOn (fun t : ℝ => ‖(Polynomial.X ^ (n - 1) : Polynomial ℂ).eval (t : ℂ)‖ ^ 2)
          (fun t : ℝ => t ^ k) (Set.uIcc 0 c) := by
        intro t ht
        rw [Set.uIcc_of_le hc] at ht
        exact heval t ht.1
      rw [intervalIntegral.integral_congr hcongr, integral_pow]
      simp
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hε_pos.le, hint ε hε_pos.le, hint 1 zero_le_one]
    have hpow : (A * 1 / ε) ^ k * (ε ^ (k + 1) / (k + 1)) = A ^ k * ε / (k + 1) := by
      rw [mul_one, div_pow, pow_succ ε k]
      field_simp [hε_pos.ne']
    rw [hpow, one_pow]
    have hlt : A ^ k * ε < 1 := by
      calc A ^ k * ε ≤ A ^ k * (2 * A ^ k)⁻¹ := by gcongr
        _ = 1 / 2 := by field_simp [hAk.ne']
        _ < 1 := by norm_num
    exact div_lt_div_of_pos_right hlt (by positivity)

private lemma partition_exists {a b : ℝ} (hab : a < b) {E : Set ℝ}
    (hEsub : E ⊆ Set.Icc a b) (N : ℕ) (hN : 1 ≤ N) :
    ∃ t : ℕ → ℝ, t 0 = a ∧ t N = b ∧ (∀ m ≤ N, t m ∈ Set.Icc a b) ∧
      (∀ m < N, t m ≤ t (m + 1)) ∧
      (∀ m ≤ N, (volume (E ∩ Set.Icc a (t m))).toReal = (m : ℝ) / N * (volume E).toReal) := by
  let f : ℝ → ℝ := fun x => (volume (E ∩ Set.Icc a x)).toReal
  have hfin : ∀ x, volume (E ∩ Set.Icc a x) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono Set.inter_subset_right)
  have hflip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact this y x (le_of_not_ge hxy)
    have hmono : f x ≤ f y := ENNReal.toReal_mono (hfin y)
      (measure_mono (Set.inter_subset_inter_right E (Set.Icc_subset_Icc_right hxy)))
    rw [abs_sub_comm (f x) (f y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hxy)]
    have hunion : E ∩ Set.Icc a y ⊆ (E ∩ Set.Icc a x) ∪ (E ∩ Set.Ioc x y) := by
      intro z ⟨hzE, hza, hzy⟩
      by_cases hzx : z ≤ x
      · exact Or.inl ⟨hzE, hza, hzx⟩
      · exact Or.inr ⟨hzE, lt_of_not_ge hzx, hzy⟩
    have hmeas : volume (E ∩ Set.Icc a y) ≤ volume (E ∩ Set.Icc a x) + volume (Set.Ioc x y) := by
      calc volume (E ∩ Set.Icc a y)
          ≤ volume ((E ∩ Set.Icc a x) ∪ (E ∩ Set.Ioc x y)) := measure_mono hunion
        _ ≤ volume (E ∩ Set.Icc a x) + volume (E ∩ Set.Ioc x y) := measure_union_le _ _
        _ ≤ volume (E ∩ Set.Icc a x) + volume (Set.Ioc x y) := by
            gcongr; exact Set.inter_subset_right
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin x, measure_Ioc_lt_top.ne⟩) hmeas
    rw [ENNReal.toReal_add (hfin x) measure_Ioc_lt_top.ne, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at htoReal
    linarith
  have hf_cont : Continuous f := hflip.continuous
  have hfa : f a = 0 := by
    have hsub : E ∩ Set.Icc a a ⊆ {a} := by
      intro z ⟨_, hza, hza'⟩; simp [le_antisymm hza' hza]
    rw [show f a = (volume (E ∩ Set.Icc a a)).toReal from rfl,
      measure_mono_null hsub (by simp)]
    simp
  have hfb : f b = (volume E).toReal := by
    simp [f, Set.inter_eq_left.mpr hEsub]
  have hstep : ∀ m : ℕ, m < N →
      ∃ t : Fin (m + 1) → ℝ, t 0 = a ∧
        (∀ j : Fin (m + 1), t j ∈ Set.Icc a b ∧ f (t j) = (j.1 : ℝ) / N * (volume E).toReal) ∧
        (∀ j : Fin m, t j.castSucc ≤ t j.succ) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ => a, rfl, fun j => ?_, fun j => Fin.elim0 j⟩
      have hj0 : j.1 = 0 := by omega
      refine ⟨⟨le_rfl, hab.le⟩, ?_⟩
      simpa [hj0] using hfa
    | succ m ih =>
      obtain ⟨t, ht0, htj, hmono⟩ := ih (Nat.lt_of_succ_lt hm)
      have hlast : t (Fin.last m) ≤ b := (htj (Fin.last m)).1.2
      have hflast : f (t (Fin.last m)) = (m : ℝ) / N * (volume E).toReal := by
        simpa using (htj (Fin.last m)).2
      have hy_ge : f (t (Fin.last m)) ≤ ((m + 1 : ℕ) : ℝ) / N * (volume E).toReal := by
        rw [hflast]
        have hvol0 : 0 ≤ (volume E).toReal := ENNReal.toReal_nonneg
        have hN0 : (0 : ℝ) < N := by positivity
        gcongr; omega
      have hy_le : ((m + 1 : ℕ) : ℝ) / N * (volume E).toReal ≤ f b := by
        rw [hfb]
        have hvol0 : 0 ≤ (volume E).toReal := ENNReal.toReal_nonneg
        have hN0 : (0 : ℝ) < N := by positivity
        have hdiv : ((m + 1 : ℕ) : ℝ) / N ≤ 1 := by
          rw [div_le_one hN0]; norm_cast; omega
        calc ((m + 1 : ℕ) : ℝ) / N * (volume E).toReal
            ≤ 1 * (volume E).toReal := by gcongr
          _ = (volume E).toReal := one_mul _
      obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc hlast hf_cont.continuousOn ⟨hy_ge, hy_le⟩
      refine ⟨Fin.snoc t x, ?_, ?_, ?_⟩
      · simp [Fin.snoc, ht0]
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last, Fin.val_last]
          exact ⟨⟨(htj (Fin.last m)).1.1.trans hxIcc.1, hxIcc.2⟩, hfx⟩
        · intro j'
          simpa [Fin.snoc_castSucc] using htj j'
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.snoc, hxIcc.1]
        · intro j'
          rw [Fin.snoc_castSucc,
            show (j'.castSucc : Fin (m + 1)).succ = (j'.succ : Fin (m + 1)).castSucc from
              Fin.ext rfl,
            Fin.snoc_castSucc]
          exact hmono j'
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨fun m => if m = 0 then a else b, rfl, rfl, ?_, ?_, ?_⟩
    · intro m hm
      interval_cases m <;> simp [hab.le]
    · intro m hm
      interval_cases m; simp [hab.le]
    · intro m hm
      interval_cases m
      · simp only [↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_div, zero_mul]
        exact hfa
      · simpa using hfb
  · obtain ⟨t, ht0, htj, hmono⟩ := hstep (N - 1) (by omega)
    refine ⟨fun m => if hm : m < N then t ⟨m, by omega⟩ else b, ?_, ?_, ?_, ?_, ?_⟩
    · simp [show (0 : ℕ) < N by omega, ht0]
    · simp
    · intro m hm
      by_cases hmN : m < N
      · simp [hmN, (htj ⟨m, by omega⟩).1]
      · have : m = N := by omega
        simp [this, hab.le]
    · intro m hm
      by_cases hm1 : m + 1 < N
      · simp only [hm, ↓reduceDIte, hm1]
        exact hmono ⟨m, by omega⟩
      · have hm_eq : m = N - 1 := by omega
        simp only [hm, ↓reduceDIte, hm1]
        exact (htj ⟨m, by omega⟩).1.2
    · intro m hm
      by_cases hmN : m < N
      · simp only [hmN, ↓reduceDIte]
        exact (htj ⟨m, by omega⟩).2
      · have : m = N := by omega
        simp only [hmN, ↓reduceDIte]
        rw [this, div_self (by positivity), one_mul]
        exact hfb

private lemma factorial_pow_bound (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ 3 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) =
        ((k + 1 : ℝ) / k) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (k + 1 : ℝ) k,
        div_pow]
      field_simp [hk0.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    have hratio : ((k + 1 : ℝ) / k) ^ k ≤ 3 := by
      have h1 : (k + 1 : ℝ) / k = (1 : ℝ) / k + 1 := by field_simp [hk0.ne']; ring
      have h2 : ((1 : ℝ) / k + 1) ^ k ≤ Real.exp 1 := by
        calc ((1 : ℝ) / k + 1) ^ k ≤ (Real.exp ((1 : ℝ) / k)) ^ k := by
              gcongr; exact Real.add_one_le_exp _
          _ = Real.exp ((k : ℕ) * ((1 : ℝ) / k)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by congr 1; field_simp [hk0.ne']
      rw [h1]
      exact h2.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    rw [hstep, Nat.add_sub_cancel]
    calc ((k + 1 : ℝ) / k) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ))
        ≤ 3 * 3 ^ (k - 1) := by gcongr
      _ = 3 ^ ((k - 1) + 1) := by rw [pow_succ']
      _ = 3 ^ k := by congr 1; omega

private lemma sum_inv_factorial_mul (n : ℕ) (hn : 1 ≤ n) :
    ∑ j : Fin n, (1 : ℝ) / ((j.1.factorial * (n - 1 - j.1).factorial : ℕ) : ℝ) =
      2 ^ (n - 1) / ((n - 1).factorial : ℝ) := by
  have hfac : ((n - 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  apply mul_right_cancel₀ hfac
  rw [Finset.sum_mul, div_mul_cancel₀ _ hfac]
  have hterm : ∀ j : Fin n,
      (1 : ℝ) / ((j.1.factorial * (n - 1 - j.1).factorial : ℕ) : ℝ) * ((n - 1).factorial : ℝ) =
        ((n - 1).choose j.1 : ℝ) := by
    intro j
    have hj : j.1 ≤ n - 1 := by omega
    rw [Nat.cast_choose ℝ hj, Nat.cast_mul, one_div, inv_mul_eq_div]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun m => ((n - 1).choose m : ℝ)) n]
  norm_cast
  have hn1 : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn1]
  exact Nat.sum_range_choose (n - 1)

private lemma const_bound (n : ℕ) (hn : 2 ≤ n) :
    (2 * n - 1 : ℝ) * ((2 ^ (n - 1) * (2 * n - 1 : ℝ) ^ (n - 1)) / ((n - 1).factorial : ℝ)) ^ 2 ≤
      24 ^ (2 * n - 1) := by
  let m := n - 1
  have hm : 1 ≤ m := by omega
  have hn_eq : (2 * n - 1 : ℝ) = 2 * m + 1 := by
    have h2 : 2 * n - 1 = 2 * m + 1 := by omega
    have h2n : 1 ≤ 2 * n := by omega
    calc (2 * n - 1 : ℝ) = ((2 * n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub h2n]; push_cast; rfl
      _ = ((2 * m + 1 : ℕ) : ℝ) := by rw [h2]
      _ = 2 * m + 1 := by push_cast; rfl
  have hpow_eq : (2 * n - 1 : ℕ) = 2 * m + 1 := by omega
  rw [hpow_eq, hn_eq]
  have h2m1 : (2 * m + 1 : ℝ) ≤ 3 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hbase : 2 ^ m * (2 * m + 1 : ℝ) ^ m / (m.factorial : ℝ) ≤ 18 ^ m := by
    calc 2 ^ m * (2 * m + 1 : ℝ) ^ m / (m.factorial : ℝ)
        ≤ 2 ^ m * (3 * m : ℝ) ^ m / (m.factorial : ℝ) := by gcongr
      _ = 2 ^ m * 3 ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ 2 ^ m * 3 ^ m * 3 ^ (m - 1) := by gcongr; exact factorial_pow_bound m hm
      _ ≤ 2 ^ m * 3 ^ m * 3 ^ m := by gcongr; norm_num; omega
      _ = (2 * 3 * 3 : ℝ) ^ m := by rw [mul_pow, mul_pow]
      _ = 18 ^ m := by norm_num
  have hlin : (2 * m + 1 : ℝ) ≤ 24 * (4 / 3 : ℝ) ^ (2 * m) := by
    have hbern : 1 + ((2 * m : ℕ) : ℝ) * (1 / 3 : ℝ) ≤ (1 + (1 / 3 : ℝ)) ^ (2 * m) :=
      one_add_mul_le_pow (by norm_num) (2 * m)
    have h43 : (1 + (1 / 3 : ℝ)) = 4 / 3 := by norm_num
    rw [h43] at hbern
    push_cast at hbern
    linarith
  calc (2 * m + 1 : ℝ) * (2 ^ m * (2 * m + 1 : ℝ) ^ m / (m.factorial : ℝ)) ^ 2
      ≤ (24 * (4 / 3 : ℝ) ^ (2 * m)) * (18 ^ m) ^ 2 := by gcongr
    _ = 24 * ((4 / 3 : ℝ) ^ (2 * m) * 18 ^ (2 * m)) := by
        rw [← pow_mul, mul_comm m 2]; ring
    _ = 24 * ((4 / 3 : ℝ) * 18) ^ (2 * m) := by rw [← mul_pow]
    _ = 24 ^ (2 * m + 1) := by norm_num; rw [← pow_succ']

private lemma exists_le_avg {a b : ℝ} {S : Set ℝ} (hSm : MeasurableSet S)
    (hSsub : S ⊆ Set.Icc a b) (hSpos : 0 < (volume S).toReal)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ x ∈ S, g x ≤ (∫ t in S, g t) / (volume S).toReal := by
  let M := (∫ t in S, g t) / (volume S).toReal
  by_contra h
  push Not at h
  have hSfin : volume S ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hSsub)
  have hSpos' : 0 < volume S := by
    by_contra h0
    have heq : volume S = 0 := le_antisymm (le_of_not_gt h0) bot_le
    simp [heq] at hSpos
  have hint_g : IntegrableOn g S :=
    (hg.continuousOn.integrableOn_Icc.mono_set hSsub)
  have hint_M : IntegrableOn (fun _ : ℝ => M) S := integrableOn_const hSfin
  have hint_sub : IntegrableOn (fun t => g t - M) S := hint_g.sub hint_M
  have hnonneg : 0 ≤ᵐ[volume.restrict S] (fun t => g t - M) := by
    change ∀ᵐ t ∂(volume.restrict S), 0 ≤ g t - M
    rw [ae_restrict_iff' hSm]
    exact ae_of_all _ fun t ht => sub_nonneg.mpr (h t ht).le
  have hsupp : Function.support (fun t => g t - M) ∩ S = S := by
    ext t
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, and_iff_right_iff_imp]
    intro ht heq
    linarith [h t ht]
  have hpos : 0 < ∫ t in S, (g t - M) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint_sub, hsupp]
    exact hSpos'
  have hzero : ∫ t in S, (g t - M) = 0 := by
    rw [integral_sub hint_g hint_M, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm,
      div_mul_cancel₀ _ hSpos.ne', sub_self]
  linarith

private lemma prod_erase_dist_ge (n : ℕ) (j : Fin n) :
    ∏ k ∈ Finset.univ.erase j, (if j.1 < k.1 then k.1 - j.1 else j.1 - k.1) =
      j.1.factorial * (n - 1 - j.1).factorial := by
  have huniv : Finset.univ.erase j =
      (Finset.univ.filter fun k : Fin n => k.1 < j.1) ∪
      (Finset.univ.filter fun k : Fin n => j.1 < k.1) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun k : Fin n => k.1 < j.1)
      (Finset.univ.filter fun k : Fin n => j.1 < k.1) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2; omega
  rw [huniv, Finset.prod_union hdisj]
  have hleft : ∏ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < j.1),
      (if j.1 < k.1 then k.1 - j.1 else j.1 - k.1) = j.1.factorial := by
    have hcongr : ∀ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < j.1),
        (if j.1 < k.1 then k.1 - j.1 else j.1 - k.1) = j.1 - k.1 := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [if_neg (by omega)]
    rw [Finset.prod_congr rfl hcongr]
    rw [← Finset.prod_Ico_id_eq_factorial j.1]
    refine Finset.prod_bij (fun k _ => j.1 - k.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_filter] at hk₁ hk₂
      ext; omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      refine ⟨⟨j.1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
  have hright : ∏ k ∈ Finset.univ.filter (fun k : Fin n => j.1 < k.1),
      (if j.1 < k.1 then k.1 - j.1 else j.1 - k.1) = (n - 1 - j.1).factorial := by
    have hcongr : ∀ k ∈ Finset.univ.filter (fun k : Fin n => j.1 < k.1),
        (if j.1 < k.1 then k.1 - j.1 else j.1 - k.1) = k.1 - j.1 := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [if_pos hk.2]
    rw [Finset.prod_congr rfl hcongr]
    rw [← Finset.prod_Ico_id_eq_factorial (n - 1 - j.1)]
    refine Finset.prod_bij (fun k _ => k.1 - j.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_filter] at hk₁ hk₂
      ext; omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      refine ⟨⟨j.1 + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
  rw [hleft, hright]

private lemma part2 (n : ℕ) (hn : 1 ≤ n) (P : Polynomial ℂ) (hdeg : P.natDegree < n)
    (a b : ℝ) (hab : a < b) (E : Set ℝ) (hEm : MeasurableSet E) (hEsub : E ⊆ Set.Icc a b)
    (hEpos : 0 < (volume E).toReal) :
    ∫ t in Set.Icc a b, ‖P.eval (t : ℂ)‖ ^ 2 ≤
      (24 * (b - a) / (volume E).toReal) ^ (2 * n - 1) *
        ∫ t in E, ‖P.eval (t : ℂ)‖ ^ 2 := by
  have hg_cont : Continuous (fun t : ℝ => ‖P.eval (t : ℂ)‖ ^ 2) := by fun_prop
  by_cases hn1 : n = 1
  · subst hn1
    have hdeg0 : P.natDegree = 0 := by omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    simp only [Polynomial.eval_C, setIntegral_const, smul_eq_mul]
    have hvol_eq : (volume.real (Set.Icc a b)) = b - a := by
      simp [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    have hvolE_eq : (volume.real E) = (volume E).toReal := rfl
    rw [hvol_eq, hvolE_eq]
    have hba : b - a ≤ (24 * (b - a) / (volume E).toReal) * (volume E).toReal := by
      rw [div_mul_cancel₀ _ hEpos.ne']
      linarith
    calc (b - a) * ‖c‖ ^ 2
        ≤ (24 * (b - a) / (volume E).toReal) * (volume E).toReal * ‖c‖ ^ 2 := by gcongr
      _ = (24 * (b - a) / (volume E).toReal) ^ (2 * 1 - 1) * ((volume E).toReal * ‖c‖ ^ 2) := by
          simp [mul_assoc]
  · have hn2 : 2 ≤ n := by omega
    let N := 2 * n - 1
    have hN : 1 ≤ N := by omega
    have hN0 : (0 : ℝ) < N := by positivity
    obtain ⟨t, ht0, htN, htIcc, htmono, htm⟩ := partition_exists hab hEsub N hN
    have hchunk : ∀ m < N, (volume (E ∩ Set.Icc (t m) (t (m + 1)))).toReal = (volume E).toReal / N := by
      intro m hm
      let A := E ∩ Set.Icc a (t m)
      let B := E ∩ Set.Icc (t m) (t (m + 1))
      have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono Set.inter_subset_right)
      have hB_fin : volume B ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono Set.inter_subset_right)
      have hAm : MeasurableSet A := hEm.inter measurableSet_Icc
      have hBm : MeasurableSet B := hEm.inter measurableSet_Icc
      have hunion : A ∪ B = E ∩ Set.Icc a (t (m + 1)) := by
        ext z
        simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_Icc]
        constructor
        · rintro (⟨hzE, h1, h2⟩ | ⟨hzE, h1, h2⟩)
          · exact ⟨hzE, h1, h2.trans (htmono m hm)⟩
          · exact ⟨hzE, (htIcc m hm.le).1.trans h1, h2⟩
        · rintro ⟨hzE, h1, h2⟩
          by_cases hzm : z ≤ t m
          · exact Or.inl ⟨hzE, h1, hzm⟩
          · exact Or.inr ⟨hzE, le_of_not_ge hzm, h2⟩
      have hinter : A ∩ B ⊆ {t m} := by
        intro z ⟨⟨_, _, h1⟩, ⟨_, h2, _⟩⟩
        simp [le_antisymm h1 h2]
      have hvol_inter : volume (A ∩ B) = 0 := measure_mono_null hinter (by simp)
      have hadd := measure_union_add_inter (μ := volume) A hBm
      rw [hunion, hvol_inter, add_zero] at hadd
      have htoReal := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add hA_fin hB_fin, htm m hm.le, htm (m + 1) hm] at htoReal
      change ((m + 1 : ℕ) : ℝ) / N * (volume E).toReal =
        (m : ℝ) / N * (volume E).toReal + (volume B).toReal at htoReal
      have hdiv : ((m + 1 : ℕ) : ℝ) / N * (volume E).toReal =
          (m : ℝ) / N * (volume E).toReal + (volume E).toReal / N := by
        push_cast; ring
      change (volume B).toReal = (volume E).toReal / N
      linarith
    have hgap : ∀ m < N, (volume E).toReal / N ≤ t (m + 1) - t m := by
      intro m hm
      have hle : volume (E ∩ Set.Icc (t m) (t (m + 1))) ≤ volume (Set.Icc (t m) (t (m + 1))) :=
        measure_mono Set.inter_subset_right
      have htoReal := ENNReal.toReal_mono measure_Icc_lt_top.ne hle
      rw [hchunk m hm, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (htmono m hm))] at htoReal
      exact htoReal
    have hx_ex : ∀ j : Fin n, ∃ x ∈ E ∩ Set.Icc (t (2 * j.1)) (t (2 * j.1 + 1)),
        ‖P.eval (x : ℂ)‖ ^ 2 ≤
          (∫ s in E ∩ Set.Icc (t (2 * j.1)) (t (2 * j.1 + 1)), ‖P.eval (s : ℂ)‖ ^ 2) /
            (volume (E ∩ Set.Icc (t (2 * j.1)) (t (2 * j.1 + 1)))).toReal := by
      intro j
      have hj : 2 * j.1 < N := by omega
      refine exists_le_avg (a := a) (b := b) (hEm.inter measurableSet_Icc) ?_ ?_ hg_cont
      · exact Set.inter_subset_left.trans hEsub
      · rw [hchunk (2 * j.1) hj]
        exact div_pos hEpos hN0
    choose x hx_mem hx_le using hx_ex
    let M := Real.sqrt ((N / (volume E).toReal) * ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2)
    have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
    have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hEsub)
    have hintE : IntegrableOn (fun s : ℝ => ‖P.eval (s : ℂ)‖ ^ 2) E :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set hEsub
    have hx_bound : ∀ j : Fin n, ‖P.eval (x j : ℂ)‖ ≤ M := by
      intro j
      have hj : 2 * j.1 < N := by omega
      have hmono_int :
          ∫ s in E ∩ Set.Icc (t (2 * j.1)) (t (2 * j.1 + 1)), ‖P.eval (s : ℂ)‖ ^ 2 ≤
            ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := by
        refine setIntegral_mono_set hintE ?_ ?_
        · exact ae_of_all _ fun s => sq_nonneg _
        · exact Filter.Eventually.of_forall Set.inter_subset_left
      have hsq : ‖P.eval (x j : ℂ)‖ ^ 2 ≤ (N / (volume E).toReal) * ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := by
        calc ‖P.eval (x j : ℂ)‖ ^ 2
            ≤ (∫ s in E ∩ Set.Icc (t (2 * j.1)) (t (2 * j.1 + 1)), ‖P.eval (s : ℂ)‖ ^ 2) /
                (volume (E ∩ Set.Icc (t (2 * j.1)) (t (2 * j.1 + 1)))).toReal := hx_le j
          _ = (N / (volume E).toReal) *
                ∫ s in E ∩ Set.Icc (t (2 * j.1)) (t (2 * j.1 + 1)), ‖P.eval (s : ℂ)‖ ^ 2 := by
              rw [hchunk (2 * j.1) hj]; field_simp [hEpos.ne', hN0.ne']
          _ ≤ (N / (volume E).toReal) * ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := by
              gcongr
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have hsep : ∀ j k : Fin n, j ≠ k →
        ((if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 : ℕ) : ℝ) * ((volume E).toReal / N) ≤
          ‖(x j : ℂ) - (x k : ℂ)‖ := by
      intro j k hjk
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsum_gap : ∀ p q : ℕ, p ≤ q → q ≤ N →
          ((q - p : ℕ) : ℝ) * ((volume E).toReal / N) ≤ t q - t p := by
        intro p q hpq hqN
        have htel : t q - t p = ∑ m ∈ Finset.Ico p q, (t (m + 1) - t m) := by
          induction q, hpq using Nat.le_induction with
          | base => simp
          | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ← ih (by omega)]; ring
        rw [htel]
        calc ((q - p : ℕ) : ℝ) * ((volume E).toReal / N)
            = ∑ _m ∈ Finset.Ico p q, ((volume E).toReal / N) := by
              simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ ∑ m ∈ Finset.Ico p q, (t (m + 1) - t m) := by
              refine Finset.sum_le_sum fun m hm => hgap m ?_
              rw [Finset.mem_Ico] at hm; omega
      by_cases hlt : j.1 < k.1
      · rw [if_pos hlt, abs_sub_comm]
        have hxj : x j ≤ t (2 * j.1 + 1) := (hx_mem j).2.2
        have hxk : t (2 * k.1) ≤ x k := (hx_mem k).2.1
        have hsub_le : ((k.1 - j.1 : ℕ) : ℝ) ≤ ((2 * k.1 - (2 * j.1 + 1) : ℕ) : ℝ) := by
          norm_cast; omega
        have hpos_step : 0 ≤ (volume E).toReal / N := div_nonneg ENNReal.toReal_nonneg hN0.le
        calc ((k.1 - j.1 : ℕ) : ℝ) * ((volume E).toReal / N)
            ≤ ((2 * k.1 - (2 * j.1 + 1) : ℕ) : ℝ) * ((volume E).toReal / N) := by gcongr
          _ ≤ t (2 * k.1) - t (2 * j.1 + 1) := hsum_gap _ _ (by omega) (by omega)
          _ ≤ x k - x j := by linarith
          _ ≤ |x k - x j| := le_abs_self _
      · have hgt : k.1 < j.1 := by omega
        rw [if_neg hlt]
        have hxk : x k ≤ t (2 * k.1 + 1) := (hx_mem k).2.2
        have hxj : t (2 * j.1) ≤ x j := (hx_mem j).2.1
        have hsub_le : ((j.1 - k.1 : ℕ) : ℝ) ≤ ((2 * j.1 - (2 * k.1 + 1) : ℕ) : ℝ) := by
          norm_cast; omega
        have hpos_step : 0 ≤ (volume E).toReal / N := div_nonneg ENNReal.toReal_nonneg hN0.le
        calc ((j.1 - k.1 : ℕ) : ℝ) * ((volume E).toReal / N)
            ≤ ((2 * j.1 - (2 * k.1 + 1) : ℕ) : ℝ) * ((volume E).toReal / N) := by gcongr
          _ ≤ t (2 * j.1) - t (2 * k.1 + 1) := hsum_gap _ _ (by omega) (by omega)
          _ ≤ x j - x k := by linarith
          _ ≤ |x j - x k| := le_abs_self _
    have hinj : Set.InjOn (fun j : Fin n => (x j : ℂ)) (Finset.univ : Finset (Fin n)) := by
      intro j _ k _ hjk
      by_contra hne
      have hpos : 0 < ‖(x j : ℂ) - (x k : ℂ)‖ := by
        have h1 : 1 ≤ if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 := by
          by_cases hlt : j.1 < k.1 <;> simp [hlt] <;> omega
        have h2 : (0 : ℝ) < ((if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 : ℕ) : ℝ) *
            ((volume E).toReal / N) := mul_pos (by exact_mod_cast h1) (div_pos hEpos hN0)
        linarith [hsep j k hne]
      simp [hjk] at hpos
    have hdeg' : P.degree < ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_natDegree).trans_lt (Nat.cast_lt.mpr hdeg)
    have hinterp := Lagrange.eq_interpolate hinj hdeg'
    have hpt : ∀ u ∈ Set.Icc a b,
        ‖P.eval (u : ℂ)‖ ≤
          M * (N * (b - a) / (volume E).toReal) ^ (n - 1) *
            (2 ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
      intro u hu
      conv_lhs => rw [hinterp, Lagrange.interpolate_apply]
      rw [Polynomial.eval_finsetSum]
      calc ‖∑ j : Fin n, (Polynomial.C (P.eval (x j : ℂ)) *
              Lagrange.basis Finset.univ (fun k => (x k : ℂ)) j).eval (u : ℂ)‖
          ≤ ∑ j : Fin n, ‖(Polynomial.C (P.eval (x j : ℂ)) *
              Lagrange.basis Finset.univ (fun k => (x k : ℂ)) j).eval (u : ℂ)‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin n, ‖P.eval (x j : ℂ)‖ *
              ∏ k ∈ Finset.univ.erase j, (‖(x j : ℂ) - (x k : ℂ)‖⁻¹ * ‖(u : ℂ) - (x k : ℂ)‖) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Lagrange.basis,
              Polynomial.eval_prod, norm_prod, Lagrange.basisDivisor, Polynomial.eval_sub,
              Polynomial.eval_X, norm_inv]
        _ ≤ ∑ j : Fin n, M *
              ∏ k ∈ Finset.univ.erase j,
                ((((if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 : ℕ) : ℝ) *
                  ((volume E).toReal / N))⁻¹ * (b - a)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul (hx_bound j) ?_ (Finset.prod_nonneg fun _ _ => by positivity) hM_nonneg
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun k hk => ?_
            have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
            have hne0 : 0 < ((if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 : ℕ) : ℝ) *
                ((volume E).toReal / N) := by
              have h1 : 1 ≤ if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 := by
                by_cases hlt : j.1 < k.1 <;> simp [hlt] <;> omega
              exact mul_pos (by exact_mod_cast h1) (div_pos hEpos hN0)
            have hnum : ‖(u : ℂ) - (x k : ℂ)‖ ≤ b - a := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              have hxkIcc : x k ∈ Set.Icc a b := hEsub (hx_mem k).1
              rw [abs_sub_le_iff]
              constructor <;> linarith [hu.1, hu.2, hxkIcc.1, hxkIcc.2]
            refine mul_le_mul ?_ hnum (norm_nonneg _) (by positivity)
            exact inv_anti₀ hne0 (hsep j k hjk)
        _ = ∑ j : Fin n, M * ((N * (b - a) / (volume E).toReal) ^ (n - 1) *
              (1 / ((j.1.factorial * (n - 1 - j.1).factorial : ℕ) : ℝ))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            rw [Finset.prod_mul_distrib]
            have hcard : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
            have hnum : ∏ _k ∈ Finset.univ.erase j, (b - a) = (b - a) ^ (n - 1) := by
              rw [Finset.prod_const, hcard]
            have hden : ∏ k ∈ Finset.univ.erase j,
                  (((if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 : ℕ) : ℝ) *
                    ((volume E).toReal / N))⁻¹ =
                (N / (volume E).toReal) ^ (n - 1) *
                  (1 / ((j.1.factorial * (n - 1 - j.1).factorial : ℕ) : ℝ)) := by
              have hprod : ∏ k ∈ Finset.univ.erase j,
                    (((if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 : ℕ) : ℝ) *
                      ((volume E).toReal / N))⁻¹ =
                  (∏ k ∈ Finset.univ.erase j,
                    (((if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 : ℕ) : ℝ))⁻¹) *
                  (∏ _k ∈ Finset.univ.erase j, ((volume E).toReal / N)⁻¹) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun k _ => mul_inv _ _
              have hinv : (∏ k ∈ Finset.univ.erase j,
                    (((if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 : ℕ) : ℝ))⁻¹) =
                  (∏ k ∈ Finset.univ.erase j,
                    ((if j.1 < k.1 then k.1 - j.1 else j.1 - k.1 : ℕ) : ℝ))⁻¹ := by
                rw [Finset.prod_inv_distrib]
              rw [hprod, Finset.prod_const, hcard, inv_div, hinv, mul_comm]
              congr 1
              rw [one_div]
              congr 1
              norm_cast
              exact prod_erase_dist_ge n j
            rw [hnum, hden, mul_div_right_comm (N : ℝ) (b - a), mul_pow]
            ring
        _ = M * (N * (b - a) / (volume E).toReal) ^ (n - 1) *
              (2 ^ (n - 1) / ((n - 1).factorial : ℝ)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, sum_inv_factorial_mul n hn]
            ring
    let C := M * (N * (b - a) / (volume E).toReal) ^ (n - 1) *
      (2 ^ (n - 1) / ((n - 1).factorial : ℝ))
    have hC_nonneg : 0 ≤ C := by positivity
    have hsq_bound : ∀ u ∈ Set.Icc a b, ‖P.eval (u : ℂ)‖ ^ 2 ≤ C ^ 2 := fun u hu => by
      have h1 := hpt u hu
      have h2 := norm_nonneg (P.eval (u : ℂ))
      nlinarith [sq_nonneg (C - ‖P.eval (u : ℂ)‖)]
    have hint_Icc : IntegrableOn (fun u : ℝ => ‖P.eval (u : ℂ)‖ ^ 2) (Set.Icc a b) :=
      hg_cont.continuousOn.integrableOn_Icc
    have hint_C : IntegrableOn (fun _ : ℝ => C ^ 2) (Set.Icc a b) :=
      integrableOn_const measure_Icc_lt_top.ne
    have hint_le : ∫ u in Set.Icc a b, ‖P.eval (u : ℂ)‖ ^ 2 ≤ ∫ _u in Set.Icc a b, C ^ 2 :=
      setIntegral_mono_on hint_Icc hint_C measurableSet_Icc hsq_bound
    rw [setIntegral_const, smul_eq_mul] at hint_le
    have hvol_Icc : volume.real (Set.Icc a b) = b - a := by
      simp [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    rw [hvol_Icc] at hint_le
    have hM_sq : M ^ 2 = (N / (volume E).toReal) * ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := by
      refine Real.sq_sqrt (mul_nonneg (div_nonneg hN0.le ENNReal.toReal_nonneg) ?_)
      exact integral_nonneg fun _ => sq_nonneg _
    have hC_eq : (b - a) * C ^ 2 =
        ((N : ℝ) * (2 ^ (n - 1) * (N : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) ^ 2) *
          ((b - a) / (volume E).toReal) ^ (2 * n - 1) *
          ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := by
      dsimp only [C]
      rw [mul_pow, mul_pow, hM_sq]
      have hpow1 : (N * (b - a) / (volume E).toReal) ^ (n - 1) =
          (N : ℝ) ^ (n - 1) * ((b - a) / (volume E).toReal) ^ (n - 1) := by
        rw [mul_div_assoc, mul_pow]
      rw [hpow1, mul_pow]
      have hpow2 : (((b - a) / (volume E).toReal) ^ (n - 1)) ^ 2 *
          ((b - a) / (volume E).toReal) =
          ((b - a) / (volume E).toReal) ^ (2 * n - 1) := by
        rw [← pow_mul, ← pow_succ]
        congr 1; omega
      calc (b - a) * ((N / (volume E).toReal * ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2) *
              (((N : ℝ) ^ (n - 1)) ^ 2 * (((b - a) / (volume E).toReal) ^ (n - 1)) ^ 2) *
              (2 ^ (n - 1) / ((n - 1).factorial : ℝ)) ^ 2)
          = ((N : ℝ) * (2 ^ (n - 1) * (N : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) ^ 2) *
              ((((b - a) / (volume E).toReal) ^ (n - 1)) ^ 2 * ((b - a) / (volume E).toReal)) *
              ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := by
            rw [mul_div_assoc, mul_pow]
            ring
        _ = ((N : ℝ) * (2 ^ (n - 1) * (N : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) ^ 2) *
              ((b - a) / (volume E).toReal) ^ (2 * n - 1) *
              ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := by
            rw [hpow2]
    have hcb : (N : ℝ) * (2 ^ (n - 1) * (N : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) ^ 2 ≤
        (24 : ℝ) ^ (2 * n - 1) := by
      have hN_cast : (N : ℝ) = 2 * n - 1 := by
        have h2n : 1 ≤ 2 * n := by omega
        change ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1
        rw [Nat.cast_sub h2n]; push_cast; rfl
      rw [hN_cast]
      exact const_bound n hn2
    have hintE_nonneg : 0 ≤ ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hratio_nonneg : 0 ≤ ((b - a) / (volume E).toReal) ^ (2 * n - 1) :=
      pow_nonneg (div_nonneg (sub_nonneg.mpr hab.le) ENNReal.toReal_nonneg) _
    calc ∫ u in Set.Icc a b, ‖P.eval (u : ℂ)‖ ^ 2
        ≤ (b - a) * C ^ 2 := hint_le
      _ = ((N : ℝ) * (2 ^ (n - 1) * (N : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) ^ 2) *
            ((b - a) / (volume E).toReal) ^ (2 * n - 1) *
            ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := hC_eq
      _ ≤ (24 : ℝ) ^ (2 * n - 1) * ((b - a) / (volume E).toReal) ^ (2 * n - 1) *
            ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := by gcongr
      _ = (24 * (b - a) / (volume E).toReal) ^ (2 * n - 1) *
            ∫ s in E, ‖P.eval (s : ℂ)‖ ^ 2 := by
          rw [← mul_pow, mul_div_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_407702.main :=
  ⟨part1, part2⟩
