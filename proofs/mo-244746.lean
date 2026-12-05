import OMAStatements.S_mo_244746

open Polynomial MeasureTheory intervalIntegral Filter
open scoped Topology

private noncomputable def polyIntegral (q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)

private lemma polyIntegral_deriv (q : Polynomial ℝ) : (polyIntegral q).derivative = q := by
  rw [polyIntegral, derivative_sum]
  calc ∑ k ∈ Finset.range (q.natDegree + 1),
        (C (q.coeff k / ((k : ℝ) + 1)) * X ^ (k + 1)).derivative
      = ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * X ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
            C_eq_natCast, ← C_eq_natCast, ← mul_assoc, ← C_mul]
          have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
          have hcast : q.coeff k / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = q.coeff k := by
            push_cast
            field_simp
          rw [hcast, Nat.add_sub_cancel]
    _ = q := by
          trans ∑ k ∈ Finset.range (q.natDegree + 1), monomial k (q.coeff k)
          · refine Finset.sum_congr rfl fun k _ => ?_
            ext i
            by_cases h : i = k
            · subst h; simp
            · simp [coeff_monomial, h, Ne.symm h]
          · exact (q.as_sum_range' (q.natDegree + 1) (Nat.lt_succ_self _)).symm

private lemma poly_intervalIntegral_eq {q : Polynomial ℝ} (a b : ℝ) :
    ∫ t in a..b, q.eval t = (polyIntegral q).eval b - (polyIntegral q).eval a := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => (polyIntegral q).eval s) (q.eval t) t := by
    intro t _
    simpa [polyIntegral_deriv q] using (polyIntegral q).hasDerivAt t
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (q.continuous.intervalIntegrable a b)

private lemma x_strictMono {n : ℕ} {x : ℕ → ℝ} (hx : ∀ i < n, x i < x (i + 1))
    {i j : ℕ} (hij : i < j) (hj : j ≤ n) : x i < x j := by
  have hrec : ∀ k : ℕ, i + k ≤ n → k ≠ 0 → x i < x (i + k) := by
    intro k hk hne
    induction k with
    | zero => contradiction
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hx i (by omega)
      · exact (ih (by omega) hk0).trans (hx (i + k) (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hk_pos : k + 1 ≠ 0 := Nat.succ_ne_zero k
  simpa [add_assoc] using hrec (k + 1) (by omega) hk_pos

private lemma x_mono_le {n : ℕ} {x : ℕ → ℝ} (hx : ∀ i < n, x i < x (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (x_strictMono hx hlt hj).le

private lemma base_poly_exists {n : ℕ} (hn : 1 ≤ n) (x : ℕ → ℝ)
    (hx : ∀ i < n, x i < x (i + 1)) (σ : ℕ → ℝ) (hσ : ∀ i < n, σ i = 1 ∨ σ i = -1) :
    ∃ B : Polynomial ℝ, (∀ j ≤ n, B.eval (x j) = 0) ∧
      ∀ i < n, ∀ t : ℝ, x i < t → t < x (i + 1) → 0 < σ i * B.eval t := by
  let m : ℕ → ℕ := fun j => if j = 0 ∨ j = n then 1 else if σ (j - 1) = σ j then 2 else 1
  have hm_pos : ∀ j, 1 ≤ m j := fun j => by
    dsimp [m]; split_ifs <;> norm_num
  let B : Polynomial ℝ :=
    C (-σ (n - 1)) * ∏ j ∈ Finset.range (n + 1), (X - C (x j)) ^ m j
  refine ⟨B, fun j hj => ?_, fun i hi t hlt1 hlt2 => ?_⟩
  · simp only [B, eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_X]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    · simp
    · simp [sub_self, zero_pow (Nat.ne_of_gt (hm_pos j))]
  · have hsig_sq : ∀ k < n, σ k * σ k = 1 := fun k hk => by
      rcases hσ k hk with h | h <;> rw [h] <;> norm_num
    have hsplit_prod : ∏ j ∈ Finset.range (n + 1), (t - x j) ^ m j =
        (∏ j ∈ Finset.range (i + 1), (t - x j) ^ m j) *
          (∏ j ∈ Finset.Ico (i + 1) n, (t - x j) ^ m j) * (t - x n) ^ m n := by
      have h1 : Finset.range (n + 1) = insert n (Finset.range n) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_range]; omega
      rw [h1, Finset.prod_insert (Finset.notMem_range_self)]
      have h2 : Finset.range n = Finset.range (i + 1) ∪ Finset.Ico (i + 1) n := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (i + 1)) (Finset.Ico (i + 1) n) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      rw [h2, Finset.prod_union hdisj]
      ring
    have hleft_pos : 0 < ∏ j ∈ Finset.range (i + 1), (t - x j) ^ m j := by
      refine Finset.prod_pos fun j hj => pow_pos ?_ _
      have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hxj : x j ≤ x i := x_mono_le hx hj_le hi.le
      linarith
    have hmid_sign : ∏ j ∈ Finset.Ico (i + 1) n, (t - x j) ^ m j =
        (∏ j ∈ Finset.Ico (i + 1) n, σ (j - 1) * σ j) *
          ∏ j ∈ Finset.Ico (i + 1) n, |t - x j| ^ m j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj_bounds := Finset.mem_Ico.mp hj
      have hj0 : j ≠ 0 := by omega
      have hjn : j ≠ n := by omega
      have hxj : x (i + 1) ≤ x j := x_mono_le hx hj_bounds.1 hj_bounds.2.le
      have hneg : t - x j < 0 := by linarith
      have habs : |t - x j| = -(t - x j) := abs_of_neg hneg
      simp only [m, if_neg (not_or.mpr ⟨hj0, hjn⟩)]
      split_ifs with hs
      · rw [hs, hsig_sq j hj_bounds.2, one_mul, habs, neg_sq]
      · have hs' : σ (j - 1) * σ j = -1 := by
          rcases hσ (j - 1) (by omega) with h1 | h1 <;>
            rcases hσ j hj_bounds.2 with h2 | h2 <;>
            simp_all
        rw [hs', pow_one, pow_one, habs]
        ring
    have hmid_pos : 0 < ∏ j ∈ Finset.Ico (i + 1) n, |t - x j| ^ m j := by
      refine Finset.prod_pos fun j hj => pow_pos (abs_pos.mpr ?_) _
      have hj_bounds := Finset.mem_Ico.mp hj
      have hxj : x (i + 1) ≤ x j := x_mono_le hx hj_bounds.1 hj_bounds.2.le
      linarith
    have htele : ∏ j ∈ Finset.Ico (i + 1) n, σ (j - 1) * σ j = σ i * σ (n - 1) := by
      have hind : ∀ k : ℕ, i + k ≤ n → 1 ≤ k →
          ∏ j ∈ Finset.Ico (i + 1) (i + k + 1), σ (j - 1) * σ j = σ i * σ (i + k) := by
        intro k hk1 hk2
        induction k with
        | zero => omega
        | succ k ih =>
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have hsplit : Finset.Ico (i + 1) (i + (k + 1) + 1) =
                insert (i + k + 1) (Finset.Ico (i + 1) (i + k + 1)) := by
              ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hsplit, Finset.prod_insert (by simp)]
            rw [ih (by omega) (by omega)]
            have hid : i + k + 1 - 1 = i + k := by omega
            rw [hid]
            calc (σ (i + k) * σ (i + k + 1)) * (σ i * σ (i + k))
                = σ i * (σ (i + k) * σ (i + k)) * σ (i + k + 1) := by ring
              _ = σ i * 1 * σ (i + k + 1) := by rw [hsig_sq (i + k) (by omega)]
              _ = σ i * σ (i + (k + 1)) := by ring_nf
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with heq | hlt
      · have : n = i + 1 := by omega
        subst this
        simp [hsig_sq i hi]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
        have hk' : n - 1 = i + (k + 1) := by omega
        have hn_eq : n = i + (k + 1) + 1 := by omega
        rw [hk', hn_eq]
        exact hind (k + 1) (by omega) (by omega)
    have hlast : (t - x n) ^ m n = -(x n - t) := by
      have hmn : m n = 1 := by simp [m]
      rw [hmn, pow_one]
      ring
    have hxn_pos : 0 < x n - t := by
      have : x (i + 1) ≤ x n := x_mono_le hx (Nat.succ_le_of_lt hi) le_rfl
      linarith
    have hB_eval : B.eval t = (-σ (n - 1)) *
        (∏ j ∈ Finset.range (n + 1), (t - x j) ^ m j) := by
      simp only [B, eval_mul, eval_C, eval_prod, eval_pow, eval_sub, eval_X]
    rw [hB_eval, hsplit_prod, hmid_sign, htele, hlast]
    calc σ i * ((-σ (n - 1)) *
          ((∏ j ∈ Finset.range (i + 1), (t - x j) ^ m j) *
            ((σ i * σ (n - 1)) * ∏ j ∈ Finset.Ico (i + 1) n, |t - x j| ^ m j) * -(x n - t)))
        = ((σ i * σ i) * (σ (n - 1) * σ (n - 1))) *
            ((∏ j ∈ Finset.range (i + 1), (t - x j) ^ m j) *
              (∏ j ∈ Finset.Ico (i + 1) n, |t - x j| ^ m j) * (x n - t)) := by ring
      _ = 1 * ((∏ j ∈ Finset.range (i + 1), (t - x j) ^ m j) *
              (∏ j ∈ Finset.Ico (i + 1) n, |t - x j| ^ m j) * (x n - t)) := by
            rw [hsig_sq i hi, hsig_sq (n - 1) (by omega), mul_one]
      _ > 0 := by
            rw [one_mul]
            exact mul_pos (mul_pos hleft_pos hmid_pos) hxn_pos

private lemma picard_solve {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (K : Fin n → Fin n → ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j)
    (hKd : ∀ i, ∑ j : Fin n, K i j * d j ≤ d i / 2)
    (hKsum : ∀ i, ∑ j : Fin n, K i j ≤ 1 / 2) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ i, v i + ∑ j : Fin n, K i j * v j = d i := by
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun u i => d i - ∑ j : Fin n, K i j * u j
  let seq : ℕ → Fin n → ℝ := Nat.rec d (fun _ prev => T prev)
  have hbox : ∀ k i, d i / 2 ≤ seq k i ∧ seq k i ≤ d i := by
    intro k
    induction k with
    | zero => intro i; change d i / 2 ≤ d i ∧ d i ≤ d i; exact ⟨by linarith [hd i], le_rfl⟩
    | succ k ih =>
      intro i
      have hsum_nonneg : 0 ≤ ∑ j : Fin n, K i j * seq k j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hK_nonneg i j) (by linarith [(ih j).1, hd j])
      have hsum_le : ∑ j : Fin n, K i j * seq k j ≤ d i / 2 := by
        calc ∑ j : Fin n, K i j * seq k j
            ≤ ∑ j : Fin n, K i j * d j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (hK_nonneg i j)
          _ ≤ d i / 2 := hKd i
      change d i / 2 ≤ T (seq k) i ∧ T (seq k) i ≤ d i
      dsimp [T]
      constructor <;> linarith
  let Dmax : ℝ := ∑ i : Fin n, d i
  have hDmax : 0 ≤ Dmax := Finset.sum_nonneg fun i _ => (hd i).le
  have hstep : ∀ k i, |seq k i - seq (k + 1) i| ≤ (1 / 2 : ℝ) ^ k * Dmax := by
    intro k
    induction k with
    | zero =>
      intro i
      change |d i - T d i| ≤ (1 / 2 : ℝ) ^ 0 * Dmax
      dsimp [T]
      have hle : |∑ j : Fin n, K i j * d j| = ∑ j : Fin n, K i j * d j :=
        abs_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hK_nonneg i j) (hd j).le)
      have hdi : d i ≤ Dmax :=
        Finset.single_le_sum (fun j _ => (hd j).le) (Finset.mem_univ i)
      rw [sub_sub_cancel, hle, pow_zero, one_mul]
      exact (hKd i).trans (by linarith [hd i])
    | succ k ih =>
      intro i
      change |T (seq k) i - T (seq (k + 1)) i| ≤ (1 / 2 : ℝ) ^ (k + 1) * Dmax
      have hdiff : T (seq k) i - T (seq (k + 1)) i =
          ∑ j : Fin n, K i j * (seq (k + 1) j - seq k j) := by
        dsimp [T]
        calc d i - ∑ j : Fin n, K i j * seq k j - (d i - ∑ j : Fin n, K i j * seq (k + 1) j)
            = (∑ j : Fin n, K i j * seq (k + 1) j) - ∑ j : Fin n, K i j * seq k j := by ring
          _ = ∑ j : Fin n, (K i j * seq (k + 1) j - K i j * seq k j) := by
              rw [← Finset.sum_sub_distrib]
          _ = ∑ j : Fin n, K i j * (seq (k + 1) j - seq k j) :=
              Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff]
      calc |∑ j : Fin n, K i j * (seq (k + 1) j - seq k j)|
          ≤ ∑ j : Fin n, |K i j * (seq (k + 1) j - seq k j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, K i j * |seq k j - seq (k + 1) j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hK_nonneg i j), abs_sub_comm]
        _ ≤ ∑ j : Fin n, K i j * ((1 / 2 : ℝ) ^ k * Dmax) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hK_nonneg i j)
        _ = (∑ j : Fin n, K i j) * ((1 / 2 : ℝ) ^ k * Dmax) := by rw [← Finset.sum_mul]
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * Dmax) :=
            mul_le_mul_of_nonneg_right (hKsum i) (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) * Dmax := by rw [pow_succ']; ring
  have hcauchy : ∀ i : Fin n, CauchySeq (fun k => seq k i) := by
    intro i
    refine cauchySeq_of_le_geometric (1 / 2) Dmax (by norm_num) fun k => ?_
    rw [Real.dist_eq]
    exact (hstep k i).trans_eq (mul_comm _ _)
  choose v hv_lim using fun i => cauchySeq_tendsto_of_complete (hcauchy i)
  refine ⟨v, fun i => ?_, fun i => ?_⟩
  · have hle : d i / 2 ≤ v i :=
      ge_of_tendsto (hv_lim i) (Filter.Eventually.of_forall fun k => (hbox k i).1)
    linarith [hd i]
  · have hlim1 : Tendsto (fun k => seq (k + 1) i) atTop (𝓝 (v i)) :=
      (hv_lim i).comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun k => T (seq k) i) atTop (𝓝 (T v i)) := by
      dsimp [T]
      refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun j _ => ?_)
      exact tendsto_const_nhds.mul (hv_lim j)
    have heq : v i = T v i := tendsto_nhds_unique hlim1 hlim2
    dsimp [T] at heq
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_244746.main := by
  intro n x y hx hy
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨C (y 0), fun i hi => ?_, fun t ht1 ht2 => by linarith⟩
    have : i = 0 := Nat.le_zero.mp hi
    subst this
    simp
  have hx_le : ∀ {i j : ℕ}, i ≤ j → j ≤ n → x i ≤ x j := fun hij hj => x_mono_le hx hij hj
  let Δ : ℕ → ℝ := fun i => y (i + 1) - y i
  have hΔ_ne : ∀ i < n, Δ i ≠ 0 := by
    intro i hi h0
    have heq : y (i + 1) = y i := sub_eq_zero.mp h0
    have hid := hy (i + 1) i hi (by omega) heq
    omega
  let σ : ℕ → ℝ := fun i => if 0 < Δ i then 1 else -1
  have hσ_sign : ∀ i < n, σ i = 1 ∨ σ i = -1 := fun i _ => by
    dsimp [σ]; split_ifs <;> simp
  have hσ_mul : ∀ i < n, 0 < σ i * Δ i := by
    intro i hi
    have hne := hΔ_ne i hi
    dsimp [σ]
    split_ifs with h
    · linarith
    · have : Δ i < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      linarith
  obtain ⟨B, hB_zero, hB_sign⟩ := base_poly_exists hn_pos x hx σ hσ_sign
  let R : ℝ := x n - x 0 + 1
  have hR_pos : 0 < R := by
    have : x 0 ≤ x n := hx_le (Nat.zero_le n) le_rfl
    linarith
  let mid : Fin n → ℝ := fun j => (x j + x (j + 1)) / 2
  let rad : Fin n → ℝ := fun j => (x (j + 1) - x j) / 4
  have hrad_pos : ∀ j : Fin n, 0 < rad j := fun j => by
    have := hx j j.isLt
    dsimp [rad]; linarith
  have hrad_lt_R : ∀ j : Fin n, 2 * rad j < R := fun j => by
    have h1 : x 0 ≤ x j := hx_le (Nat.zero_le j) j.isLt.le
    have h2 : x (j + 1) ≤ x n := hx_le j.isLt le_rfl
    dsimp [rad, R]; linarith
  let α : Fin n → ℝ := fun j => 1 - (rad j / R) ^ 2
  let β : Fin n → ℝ := fun j => 1 - (2 * rad j / R) ^ 2
  have hα_bounds : ∀ j : Fin n, 0 < α j ∧ α j < 1 := fun j => by
    have hr := hrad_pos j
    have hlt : rad j < R := by linarith [hrad_lt_R j]
    have hdiv : 0 < rad j / R := div_pos hr hR_pos
    have hdiv1 : rad j / R < 1 := (div_lt_one hR_pos).mpr hlt
    have hsq1 : (rad j / R) ^ 2 < 1 := by nlinarith
    have hsq0 : 0 < (rad j / R) ^ 2 := sq_pos_of_pos hdiv
    constructor <;> linarith [sq_nonneg (rad j / R)]
  have hβ_bounds : ∀ j : Fin n, 0 < β j ∧ β j < α j := fun j => by
    have hr := hrad_pos j
    have hlt := hrad_lt_R j
    have hdiv0 : 0 < 2 * rad j / R := div_pos (by linarith) hR_pos
    have hdiv1 : 2 * rad j / R < 1 := (div_lt_one hR_pos).mpr hlt
    have hsq1 : (2 * rad j / R) ^ 2 < 1 := by nlinarith
    have hle : rad j / R < 2 * rad j / R := by
      apply div_lt_div_of_pos_right (by linarith) hR_pos
    have hsq_lt : (rad j / R) ^ 2 < (2 * rad j / R) ^ 2 :=
      pow_lt_pow_left₀ hle (div_nonneg hr.le hR_pos.le) (by norm_num)
    constructor <;> linarith
  let H : ℕ → Fin n → Polynomial ℝ := fun N j =>
    (1 - C (R⁻¹ ^ 2) * (X - C (mid j)) ^ 2) ^ (2 * N)
  have hH_eval : ∀ N (j : Fin n) (t : ℝ),
      (H N j).eval t = (1 - ((t - mid j) / R) ^ 2) ^ (2 * N) := by
    intro N j t
    simp only [H, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    congr 2; ring
  have hH_nonneg : ∀ N (j : Fin n) (t : ℝ), 0 ≤ (H N j).eval t := by
    intro N j t
    rw [hH_eval, pow_mul]
    positivity
  have hmid_dist_in : ∀ (j : Fin n) (t : ℝ), x 0 ≤ t → t ≤ x n → |t - mid j| < R := by
    intro j t ht0 htn
    have h1 : x 0 ≤ mid j := by
      have : x 0 ≤ x j := hx_le (Nat.zero_le j) j.isLt.le
      have : x j < x (j + 1) := hx j j.isLt
      dsimp [mid]; linarith
    have h2 : mid j ≤ x n := by
      have : x (j + 1) ≤ x n := hx_le j.isLt le_rfl
      have : x j < x (j + 1) := hx j j.isLt
      dsimp [mid]; linarith
    rw [abs_lt]
    dsimp [R]; constructor <;> linarith
  let d : Fin n → ℝ := fun i => σ i * Δ i
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i => hσ_mul i i.isLt
  have hA_diag_lb : ∀ j : Fin n, ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, c * (α j) ^ (2 * N) ≤
        ∫ t in x j..x (j + 1), σ j * B.eval t * (H N j).eval t := by
    intro j
    let a := mid j - rad j
    let b := mid j + rad j
    have ha_gt : x j < a := by
      have := hx j j.isLt; dsimp [a, mid, rad]; linarith
    have hb_lt : b < x (j + 1) := by
      have := hx j j.isLt; dsimp [b, mid, rad]; linarith
    have hab : a ≤ b := by dsimp [a, b]; linarith [hrad_pos j]
    let f : ℝ → ℝ := fun t => σ j * B.eval t
    have hf_cont : ContinuousOn f (Set.Icc a b) :=
      (continuous_const.mul B.continuous).continuousOn
    obtain ⟨t₀, ht₀, ht₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hf_cont
    have hm_pos : 0 < f t₀ := by
      apply hB_sign j j.isLt
      · have := Set.mem_Icc.mp ht₀; linarith
      · have := Set.mem_Icc.mp ht₀; linarith
    refine ⟨(b - a) * f t₀, mul_pos (by dsimp [a, b]; linarith [hrad_pos j]) hm_pos, fun N => ?_⟩
    have hsub : Set.Icc a b ⊆ Set.Icc (x j) (x (j + 1)) := by
      intro t ht; have := Set.mem_Icc.mp ht; exact ⟨by linarith, by linarith⟩
    have h_ab_le : (b - a) * f t₀ * (α j) ^ (2 * N) ≤
        ∫ t in a..b, σ j * B.eval t * (H N j).eval t := by
      have hconst : (b - a) * (f t₀ * (α j) ^ (2 * N)) =
          ∫ _t in a..b, f t₀ * (α j) ^ (2 * N) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [mul_assoc, hconst]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const ?_ fun t ht => ?_
      · exact ((continuous_const.mul B.continuous).mul (H N j).continuous).intervalIntegrable a b
      · have hft : f t₀ ≤ σ j * B.eval t := ht₀_min ht
        have hHt : (α j) ^ (2 * N) ≤ (H N j).eval t := by
          rw [hH_eval]
          refine pow_le_pow_left₀ (hα_bounds j).1.le ?_ _
          have hdist : |t - mid j| ≤ rad j := by
            have := Set.mem_Icc.mp ht
            rw [abs_le]; dsimp [a, b] at *; constructor <;> linarith
          have hsq : ((t - mid j) / R) ^ 2 ≤ (rad j / R) ^ 2 := by
            have h1 : |t - mid j| / R ≤ rad j / R := div_le_div_of_nonneg_right hdist hR_pos.le
            have : ((t - mid j) / R) ^ 2 = (|t - mid j| / R) ^ 2 := by
              rw [div_pow, div_pow, sq_abs]
            rw [this]
            exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hR_pos.le) h1 2
          dsimp [α]; linarith
        exact mul_le_mul hft hHt (pow_nonneg (hα_bounds j).1.le _) (le_trans hm_pos.le hft)
    have hmono_int : ∫ t in a..b, σ j * B.eval t * (H N j).eval t ≤
        ∫ t in x j..x (j + 1), σ j * B.eval t * (H N j).eval t := by
      have hleft_nn : 0 ≤ ∫ t in x j..a, σ j * B.eval t * (H N j).eval t := by
        refine intervalIntegral.integral_nonneg ha_gt.le fun t ht => ?_
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · simp [hB_zero j j.isLt.le]
        · exact mul_nonneg (hB_sign j j.isLt t hlt (by linarith [ht.2])).le (hH_nonneg N j t)
      have hright_nn : 0 ≤ ∫ t in b..x (j + 1), σ j * B.eval t * (H N j).eval t := by
        refine intervalIntegral.integral_nonneg hb_lt.le fun t ht => ?_
        rcases eq_or_lt_of_le ht.2 with hteq | hlt
        · rw [hteq]; simp [hB_zero (j + 1) j.isLt]
        · exact mul_nonneg (hB_sign j j.isLt t (by linarith [ht.1]) hlt).le (hH_nonneg N j t)
      have hint_full : IntervalIntegrable (fun t => σ j * B.eval t * (H N j).eval t)
          volume (x j) (x (j + 1)) :=
        ((continuous_const.mul B.continuous).mul (H N j).continuous).intervalIntegrable _ _
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_full.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ha_gt.le, by linarith⟩))))
        (hint_full.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ha_gt.le, by linarith⟩))))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha_gt.le, by linarith⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_lt.le⟩))))
        (hint_full.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_lt.le⟩))))
      linarith
    exact h_ab_le.trans hmono_int
  have hA_off_ub : ∀ i j : Fin n, i ≠ j → ∃ Cij : ℝ, 0 ≤ Cij ∧
      ∀ N : ℕ, ∫ t in x i..x (i + 1), σ i * B.eval t * (H N j).eval t ≤ Cij * (β j) ^ (2 * N) := by
    intro i j hij
    have hxi : x i ≤ x (i + 1) := (hx i i.isLt).le
    let f : ℝ → ℝ := fun t => σ i * B.eval t
    have hf_cont : ContinuousOn f (Set.Icc (x i) (x (i + 1))) :=
      (continuous_const.mul B.continuous).continuousOn
    obtain ⟨t₁, _, ht₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x i, Set.left_mem_Icc.mpr hxi⟩ hf_cont
    have hM_nonneg : 0 ≤ f t₁ := by
      have : f (x i) ≤ f t₁ := ht₁_max (Set.left_mem_Icc.mpr hxi)
      have hf0 : f (x i) = 0 := by simp [f, hB_zero i i.isLt.le]
      linarith
    refine ⟨(x (i + 1) - x i) * f t₁, mul_nonneg (by linarith) hM_nonneg, fun N => ?_⟩
    have hconst : ∫ _t in x i..x (i + 1), f t₁ * (β j) ^ (2 * N) =
        (x (i + 1) - x i) * f t₁ * (β j) ^ (2 * N) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hxi
      (((continuous_const.mul B.continuous).mul (H N j).continuous).intervalIntegrable _ _)
      intervalIntegrable_const fun t ht => ?_
    have ht_mem := Set.mem_Icc.mp ht
    have hft_nn : 0 ≤ f t := by
      rcases eq_or_lt_of_le ht_mem.1 with rfl | h1
      · simp [f, hB_zero i i.isLt.le]
      · rcases eq_or_lt_of_le ht_mem.2 with h2 | h2
        · rw [h2]; simp [f, hB_zero (i + 1) i.isLt]
        · exact (hB_sign i i.isLt t h1 h2).le
    have hft : f t ≤ f t₁ := ht₁_max ht
    have hHt : (H N j).eval t ≤ (β j) ^ (2 * N) := by
      rw [hH_eval]
      have hx0_le : x 0 ≤ t := (hx_le (Nat.zero_le i) i.isLt.le).trans ht_mem.1
      have hle_xn : t ≤ x n := ht_mem.2.trans (hx_le i.isLt le_rfl)
      have hdist_R : |t - mid j| < R := hmid_dist_in j t hx0_le hle_xn
      have h1_sub_nn : 0 ≤ 1 - ((t - mid j) / R) ^ 2 := by
        have hdiv : |t - mid j| / R < 1 := (div_lt_one hR_pos).mpr hdist_R
        have : ((t - mid j) / R) ^ 2 = (|t - mid j| / R) ^ 2 := by
          rw [div_pow, div_pow, sq_abs]
        rw [this]
        nlinarith [div_nonneg (abs_nonneg (t - mid j)) hR_pos.le]
      have hdist_rad : 2 * rad j ≤ |t - mid j| := by
        have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle_xj : x (i + 1) ≤ x j := hx_le hlt j.isLt.le
          have : t ≤ x j := ht_mem.2.trans hle_xj
          have : 2 * rad j ≤ mid j - t := by dsimp [mid, rad]; linarith
          have : mid j - t ≤ |t - mid j| := by rw [abs_sub_comm]; exact le_abs_self _
          linarith
        · have hle_xi : x (j + 1) ≤ x i := hx_le hgt i.isLt.le
          have : x (j + 1) ≤ t := hle_xi.trans ht_mem.1
          have : 2 * rad j ≤ t - mid j := by dsimp [mid, rad]; linarith
          exact this.trans (le_abs_self _)
      refine pow_le_pow_left₀ h1_sub_nn ?_ _
      have hdiv : 2 * rad j / R ≤ |t - mid j| / R :=
        div_le_div_of_nonneg_right hdist_rad hR_pos.le
      have : ((t - mid j) / R) ^ 2 = (|t - mid j| / R) ^ 2 := by
        rw [div_pow, div_pow, sq_abs]
      rw [this]
      have hsq : (2 * rad j / R) ^ 2 ≤ (|t - mid j| / R) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (by linarith [hrad_pos j]) hR_pos.le) hdiv 2
      dsimp [β]; linarith
    exact mul_le_mul hft hHt (hH_nonneg N j t) hM_nonneg
  choose c_diag hc_diag_pos hc_diag_lb using hA_diag_lb
  have hratio_tendsto : ∀ i j : Fin n, i ≠ j →
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (∫ t in x i..x (i + 1), σ i * B.eval t * (H N j).eval t) /
          (∫ t in x j..x (j + 1), σ j * B.eval t * (H N j).eval t) ≤
            min (1 / (2 * (n : ℝ))) ((d i / 2) / ∑ k : Fin n, d k) := by
    intro i j hij
    obtain ⟨Cij, hCij_nn, hCij_ub⟩ := hA_off_ub i j hij
    let r := β j / α j
    have hr0 : 0 ≤ r := div_nonneg (hβ_bounds j).1.le (hα_bounds j).1.le
    have hr1 : r < 1 := (div_lt_one (hα_bounds j).1).mpr (hβ_bounds j).2
    let ε := min (1 / (2 * (n : ℝ))) ((d i / 2) / ∑ k : Fin n, d k)
    have hDsum_pos : 0 < ∑ k : Fin n, d k :=
      Finset.sum_pos (fun k _ => hd_pos k) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    have hε_pos : 0 < ε := lt_min (by positivity) (div_pos (by linarith [hd_pos i]) hDsum_pos)
    have htend : Tendsto (fun N : ℕ => (Cij / c_diag j) * (r ^ 2) ^ N) atTop (𝓝 0) := by
      have hpow : Tendsto (fun N : ℕ => (r ^ 2) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith)
      simpa using tendsto_const_nhds.mul hpow
    obtain ⟨N₀, hN₀⟩ := (htend.eventually (gt_mem_nhds hε_pos)).exists_forall_of_atTop
    refine ⟨N₀, fun N hN => ?_⟩
    have hden_pos : 0 < c_diag j * (α j) ^ (2 * N) :=
      mul_pos (hc_diag_pos j) (pow_pos (hα_bounds j).1 _)
    have hden_le := hc_diag_lb j N
    have hnum_le := hCij_ub N
    have hnum_nn : 0 ≤ ∫ t in x i..x (i + 1), σ i * B.eval t * (H N j).eval t := by
      refine intervalIntegral.integral_nonneg (hx i i.isLt).le fun t ht => ?_
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · simp [hB_zero i i.isLt.le]
      · rcases eq_or_lt_of_le ht.2 with h2 | h2
        · rw [h2]; simp [hB_zero (i + 1) i.isLt]
        · exact mul_nonneg (hB_sign i i.isLt t h1 h2).le (hH_nonneg N j t)
    calc (∫ t in x i..x (i + 1), σ i * B.eval t * (H N j).eval t) /
          (∫ t in x j..x (j + 1), σ j * B.eval t * (H N j).eval t)
        ≤ (Cij * (β j) ^ (2 * N)) / (c_diag j * (α j) ^ (2 * N)) :=
          div_le_div₀ (mul_nonneg hCij_nn (pow_nonneg (hβ_bounds j).1.le _))
            hnum_le hden_pos hden_le
      _ = (Cij / c_diag j) * (r ^ 2) ^ N := by
          dsimp [r]
          rw [← pow_mul, div_pow, pow_mul, pow_mul]
          ring
      _ ≤ ε := (hN₀ N hN).le
  choose N₀ hN₀ using hratio_tendsto
  let N : ℕ := Finset.univ.sup fun p : Fin n × Fin n =>
    if h : p.1 ≠ p.2 then N₀ p.1 p.2 h else 0
  have hN_ge : ∀ i j : Fin n, ∀ hij : i ≠ j, N₀ i j hij ≤ N := fun i j hij => by
    have hle := Finset.le_sup (f := fun p : Fin n × Fin n =>
      if h : p.1 ≠ p.2 then N₀ p.1 p.2 h else 0) (Finset.mem_univ (i, j))
    dsimp only at hle
    rwa [dif_pos hij] at hle
  let A : Fin n → Fin n → ℝ := fun i j =>
    ∫ t in x i..x (i + 1), σ i * B.eval t * (H N j).eval t
  have hA_nn : ∀ i j : Fin n, 0 ≤ A i j := fun i j => by
    refine intervalIntegral.integral_nonneg (hx i i.isLt).le fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · simp [hB_zero i i.isLt.le]
    · rcases eq_or_lt_of_le ht.2 with h2 | h2
      · rw [h2]; simp [hB_zero (i + 1) i.isLt]
      · exact mul_nonneg (hB_sign i i.isLt t h1 h2).le (hH_nonneg N j t)
  have hA_diag_pos : ∀ j : Fin n, 0 < A j j := fun j =>
    lt_of_lt_of_le (mul_pos (hc_diag_pos j) (pow_pos (hα_bounds j).1 _)) (hc_diag_lb j N)
  let K : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else A i j / A j j
  have hK_nn : ∀ i j, 0 ≤ K i j := fun i j => by
    dsimp [K]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hA_nn i j) (hA_diag_pos j).le
  have hK_le : ∀ i j : Fin n, K i j ≤ min (1 / (2 * (n : ℝ))) ((d i / 2) / ∑ k : Fin n, d k) := by
    intro i j
    dsimp [K]; split_ifs with h
    · exact le_min (by positivity) (div_nonneg (by linarith [hd_pos i])
        (Finset.sum_nonneg fun k _ => (hd_pos k).le))
    · exact hN₀ i j h N (hN_ge i j h)
  have hKd : ∀ i : Fin n, ∑ j : Fin n, K i j * d j ≤ d i / 2 := by
    intro i
    have hDsum_pos : 0 < ∑ k : Fin n, d k :=
      Finset.sum_pos (fun k _ => hd_pos k) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    calc ∑ j : Fin n, K i j * d j
        ≤ ∑ j : Fin n, ((d i / 2) / ∑ k : Fin n, d k) * d j :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right ((hK_le i j).trans (min_le_right _ _)) (hd_pos j).le
      _ = ((d i / 2) / ∑ k : Fin n, d k) * ∑ j : Fin n, d j := by rw [← Finset.mul_sum]
      _ = d i / 2 := div_mul_cancel₀ _ hDsum_pos.ne'
  have hKsum : ∀ i : Fin n, ∑ j : Fin n, K i j ≤ 1 / 2 := by
    intro i
    calc ∑ j : Fin n, K i j
        ≤ ∑ _j : Fin n, (1 / (2 * (n : ℝ))) :=
          Finset.sum_le_sum fun j _ => (hK_le i j).trans (min_le_left _ _)
      _ = (n : ℝ) * (1 / (2 * (n : ℝ))) := by simp
      _ = 1 / 2 := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          field_simp
  obtain ⟨v, hv_pos, hv_eq⟩ := picard_solve d hd_pos K hK_nn hKd hKsum
  let w : Fin n → ℝ := fun j => v j / A j j
  have hw_pos : ∀ j : Fin n, 0 < w j := fun j => div_pos (hv_pos j) (hA_diag_pos j)
  let q : Polynomial ℝ := B * ∑ j : Fin n, C (w j) * H N j
  let p : Polynomial ℝ := C (y 0 - (polyIntegral q).eval (x 0)) + polyIntegral q
  have hp_deriv : p.derivative = q := by
    simp [p, polyIntegral_deriv]
  have hq_zero : ∀ j ≤ n, q.eval (x j) = 0 := by
    intro j hj
    simp [q, hB_zero j hj]
  have hq_sign : ∀ i < n, ∀ t : ℝ, x i < t → t < x (i + 1) → 0 < σ i * q.eval t := by
    intro i hi t h1 h2
    have hsum_pos : 0 < ∑ j : Fin n, w j * (H N j).eval t := by
      let i' : Fin n := ⟨i, hi⟩
      have hterm_pos : 0 < w i' * (H N i').eval t := by
        refine mul_pos (hw_pos i') ?_
        rw [hH_eval]
        refine pow_pos ?_ _
        have hx0_le : x 0 ≤ t := (hx_le (Nat.zero_le i) hi.le).trans h1.le
        have hle_xn : t ≤ x n := h2.le.trans (hx_le hi le_rfl)
        have hdist : |t - mid i'| < R := hmid_dist_in i' t hx0_le hle_xn
        have hdiv : |t - mid i'| / R < 1 := (div_lt_one hR_pos).mpr hdist
        have : ((t - mid i') / R) ^ 2 = (|t - mid i'| / R) ^ 2 := by
          rw [div_pow, div_pow, sq_abs]
        rw [this]
        nlinarith [div_nonneg (abs_nonneg (t - mid i')) hR_pos.le]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hw_pos j).le (hH_nonneg N j t))
        ⟨i', Finset.mem_univ i', hterm_pos⟩
    have hq_eval : q.eval t = B.eval t * ∑ j : Fin n, w j * (H N j).eval t := by
      dsimp only [q]
      rw [eval_mul, eval_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C]
    rw [hq_eval, ← mul_assoc]
    exact mul_pos (hB_sign i hi t h1 h2) hsum_pos
  have hp_diff : ∀ i < n, p.eval (x (i + 1)) - p.eval (x i) = Δ i := by
    intro i hi
    let i' : Fin n := ⟨i, hi⟩
    have hp_sub : p.eval (x (i + 1)) - p.eval (x i) = ∫ t in x i..x (i + 1), q.eval t := by
      rw [poly_intervalIntegral_eq]
      simp only [p, eval_add, eval_C]
      ring
    have hmul_int : σ i * (p.eval (x (i + 1)) - p.eval (x i)) =
        ∫ t in x i..x (i + 1), σ i * q.eval t := by
      rw [hp_sub, intervalIntegral.integral_const_mul]
    have hsum_int : ∫ t in x i..x (i + 1), σ i * q.eval t =
        ∑ j : Fin n, w j * A i' j := by
      have heq_fn : (fun t : ℝ => σ i * q.eval t) =
          fun t => ∑ j : Fin n, w j * (σ i * B.eval t * (H N j).eval t) := by
        ext t
        dsimp only [q]
        rw [eval_mul, eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eval_mul, eval_C]
        ring
      rw [heq_fn, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro j _
        exact ((continuous_const.mul ((continuous_const.mul B.continuous).mul
          (H N j).continuous))).intervalIntegrable _ _
    have hAw : ∑ j : Fin n, w j * A i' j = d i' := by
      have hsplit : ∑ j : Fin n, w j * A i' j =
          v i' + ∑ j : Fin n, K i' j * v j := by
        have hdiag : ∀ j : Fin n, w j * A i' j =
            (if i' = j then v j else 0) + K i' j * v j := by
          intro j
          dsimp [K, w]
          split_ifs with h
          · subst h; rw [zero_mul, add_zero, div_mul_cancel₀ _ (hA_diag_pos i').ne']
          · ring
        simp_rw [hdiag, Finset.sum_add_distrib]
        simp
      rw [hsplit]
      exact hv_eq i'
    have hσ_sq : σ i * σ i = 1 := by rcases hσ_sign i hi with h | h <;> rw [h] <;> norm_num
    have hmul : σ i * (p.eval (x (i + 1)) - p.eval (x i)) = σ i * Δ i := by
      rw [hmul_int, hsum_int, hAw]
    calc p.eval (x (i + 1)) - p.eval (x i)
        = (σ i * σ i) * (p.eval (x (i + 1)) - p.eval (x i)) := by rw [hσ_sq, one_mul]
      _ = σ i * (σ i * (p.eval (x (i + 1)) - p.eval (x i))) := by ring
      _ = σ i * (σ i * Δ i) := by rw [hmul]
      _ = (σ i * σ i) * Δ i := by ring
      _ = Δ i := by rw [hσ_sq, one_mul]
  have hp_vals : ∀ i ≤ n, p.eval (x i) = y i := by
    intro i hi
    induction i with
    | zero => simp [p]
    | succ i ih =>
      have hi' : i < n := hi
      have := hp_diff i hi'
      have ih' := ih hi'.le
      dsimp [Δ] at this
      linarith
  refine ⟨p, fun i hi => ⟨hp_vals i hi, by rw [hp_deriv]; exact hq_zero i hi⟩, fun t ht0 htn => ?_⟩
  rw [hp_deriv]
  constructor
  · intro hqt
    by_contra hnone
    push Not at hnone
    let idx := Finset.Icc (0 : ℕ) n |>.filter (fun j => x j < t)
    have h0_mem : 0 ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, ht0⟩
    have hne : idx.Nonempty := ⟨0, h0_mem⟩
    let i := idx.max' hne
    have hi_mem := Finset.mem_filter.mp (idx.max'_mem hne)
    have hi_le : i ≤ n := (Finset.mem_Icc.mp hi_mem.1).2
    have hxi_lt : x i < t := hi_mem.2
    have hi_lt : i < n := by
      by_contra hge
      have hin : i = n := by omega
      rw [hin] at hxi_lt
      linarith
    have hlt_next : t < x (i + 1) := by
      by_contra hge
      have hle : x (i + 1) ≤ t := not_lt.mp hge
      have hlt' : x (i + 1) < t := lt_of_le_of_ne hle (Ne.symm (hnone (i + 1) hi_lt))
      have hnext_mem : i + 1 ∈ idx :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi_lt⟩, hlt'⟩
      have := idx.le_max' (i + 1) hnext_mem
      omega
    have hpos := hq_sign i hi_lt t hxi_lt hlt_next
    rw [hqt, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨i, hi, rfl⟩
    exact hq_zero i hi
