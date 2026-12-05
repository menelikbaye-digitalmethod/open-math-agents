import OMAStatements.S_oeis_a058265

open OMA.S_oeis_a058265 (A)

section Helpers

open Filter Topology

private noncomputable def θ₃ (r : ℝ) : ℝ := ∑' n : ℤ, r ^ (n.natAbs ^ 2)

private noncomputable def θ₄ (r : ℝ) : ℝ := ∑' n : ℤ, (-1 : ℝ) ^ n * r ^ (n.natAbs ^ 2)

private noncomputable def θ₂_of (s : ℝ) : ℝ := ∑' n : ℤ, s ^ ((2 * n + 1).natAbs ^ 2)

private noncomputable def Eprod (r : ℝ) : ℝ := ∏' n : ℕ, (1 - r ^ (n + 1))

private def qFact (q : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

private def qBinom (q : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => qBinom q m (k + 1) + q ^ (m - k) * qBinom q m k

/-! ### Part 1: Basic Summability, Multipliability, and Positivity -/

private lemma summable_pow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℤ => r ^ n.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one hr0 hr1
  · have h : (fun n : ℕ => r ^ (-(n : ℤ)).natAbs) = fun n : ℕ => r ^ n := by
      ext n; simp
    rw [h]
    exact summable_geometric_of_lt_one hr0 hr1

private lemma summable_norm_zpow_mul_pow_sq {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz : z ≠ 0) :
    Summable (fun n : ℤ => ‖z ^ n * r ^ (n.natAbs ^ 2)‖) := by
  let M : ℝ := max ‖z‖ ‖z‖⁻¹
  have hM1 : 1 ≤ M := by
    by_cases h : 1 ≤ ‖z‖
    · exact le_trans h (le_max_left _ _)
    · push Not at h
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have : 1 ≤ ‖z‖⁻¹ := one_le_inv₀ hpos |>.mpr h.le
      exact le_trans this (le_max_right _ _)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have h_tendsto : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have h_pos : (0 : ℝ) < (2 * M)⁻¹ := by positivity
  obtain ⟨K, hK⟩ := (h_tendsto.eventually (gt_mem_nhds h_pos)).exists_forall_of_atTop
  have h_dom : Summable (fun n : ℤ => (1 / 2 : ℝ) ^ n.natAbs) :=
    summable_pow_natAbs (by norm_num) (by norm_num)
  refine h_dom.of_norm_bounded_eventually ?_
  have hfin : Set.Finite {n : ℤ | n.natAbs < K} := by
    refine (Set.finite_Icc (-(K : ℤ)) K).subset ?_
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    simp only [Set.mem_Icc]
    omega
  rw [Filter.eventually_cofinite]
  refine hfin.subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq, norm_norm] at hn ⊢
  by_contra hge
  push Not at hge
  apply hn
  have hpow_le : r ^ n.natAbs ≤ (2 * M)⁻¹ := (hK n.natAbs hge).le
  have hz_le : ‖z ^ n‖ ≤ M ^ n.natAbs := by
    cases n with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, norm_pow, Int.natAbs_natCast]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) k
    | negSucc k =>
      simp only [zpow_negSucc, norm_inv, norm_pow, Int.natAbs_negSucc]
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) (k + 1)
  have hMr : M * r ^ n.natAbs ≤ 1 / 2 := by
    calc M * r ^ n.natAbs ≤ M * (2 * M)⁻¹ := mul_le_mul_of_nonneg_left hpow_le hMpos.le
    _ = 1 / 2 := by field_simp
  calc ‖z ^ n * r ^ (n.natAbs ^ 2)‖
      = ‖z ^ n‖ * ‖r ^ (n.natAbs ^ 2)‖ := norm_mul _ _
    _ = ‖z ^ n‖ * (r ^ n.natAbs) ^ n.natAbs := by
        rw [norm_pow, Real.norm_of_nonneg hr0.le, ← pow_mul, sq]
    _ ≤ M ^ n.natAbs * (r ^ n.natAbs) ^ n.natAbs :=
        mul_le_mul_of_nonneg_right hz_le (by positivity)
    _ = (M * r ^ n.natAbs) ^ n.natAbs := (mul_pow _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ n.natAbs := pow_le_pow_left₀ (by positivity) hMr _

private lemma summable_θ₃ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℤ => r ^ (n.natAbs ^ 2)) := by
  have h := (summable_norm_zpow_mul_pow_sq hr0 hr1 one_ne_zero).of_norm
  simpa using h

private lemma summable_θ₄_norm {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℤ => ‖(-1 : ℝ) ^ n * r ^ (n.natAbs ^ 2)‖) :=
  summable_norm_zpow_mul_pow_sq hr0 hr1 (by norm_num)

private lemma summable_θ₄ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℤ => (-1 : ℝ) ^ n * r ^ (n.natAbs ^ 2)) :=
  (summable_θ₄_norm hr0 hr1).of_norm

private lemma summable_θ₂_of {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Summable (fun n : ℤ => s ^ ((2 * n + 1).natAbs ^ 2)) := by
  refine (summable_pow_natAbs hs0.le hs1).of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
  refine pow_le_pow_of_le_one hs0.le hs1.le ?_
  have h1 : n.natAbs ≤ (2 * n + 1).natAbs := by omega
  have h2 : (2 * n + 1).natAbs ≤ (2 * n + 1).natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
  exact le_trans h1 h2

private lemma summable_geom_odd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℝ) :
    Summable (fun k : ℕ => c * r ^ (2 * k + 1)) := by
  have h : Summable (fun k : ℕ => (r ^ 2) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by nlinarith)
  have h2 := h.mul_left (c * r)
  refine h2.congr fun k => ?_
  rw [pow_add, pow_one, pow_mul]
  ring

private lemma summable_geom_shift {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℝ) :
    Summable (fun k : ℕ => c * r ^ (k + 1)) := by
  have h := (summable_geometric_of_lt_one hr0 hr1).mul_left (c * r)
  refine h.congr fun k => ?_
  rw [pow_succ]; ring

private lemma multipliable_one_sub_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Multipliable (fun n : ℕ => 1 - r ^ (n + 1)) := by
  have h := Real.multipliable_one_add_of_summable (summable_geom_shift hr0 hr1 (-1))
  refine h.congr fun n => ?_
  ring

private lemma Eprod_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < Eprod r := by
  have hsum : Summable (fun n : ℕ => Real.log (1 + (-1 : ℝ) * r ^ (n + 1))) :=
    Real.summable_log_one_add_of_summable (summable_geom_shift hr0 hr1 (-1))
  have hpos : ∀ n : ℕ, 0 < 1 - r ^ (n + 1) := by
    intro n
    have : r ^ (n + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
    linarith
  have hlog : Summable (fun n : ℕ => Real.log (1 - r ^ (n + 1))) :=
    hsum.congr fun n => by ring_nf
  rw [Eprod, ← Real.rexp_tsum_eq_tprod hpos hlog]
  exact Real.exp_pos _

private lemma tendsto_qFact_Eprod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (qFact r) atTop (𝓝 (Eprod r)) :=
  (multipliable_one_sub_pow_real hr0 hr1).hasProd.tendsto_prod_nat

private lemma qFact_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) : 0 < qFact r n := by
  refine Finset.prod_pos fun j _ => ?_
  have : r ^ (j + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  linarith

private lemma qFact_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) : qFact r n ≤ 1 := by
  refine Finset.prod_le_one (fun j _ => ?_) (fun j _ => ?_)
  · have : r ^ (j + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
    linarith
  · have : 0 ≤ r ^ (j + 1) := pow_nonneg hr0 _
    linarith

private lemma qFact_antitone {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Antitone (qFact r) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [qFact, Finset.prod_range_succ, ← qFact]
  have h1 : 1 - r ^ (n + 1) ≤ 1 := by linarith [pow_nonneg hr0 (n + 1)]
  have h2 : 0 ≤ qFact r n := (qFact_pos hr0 hr1 n).le
  nlinarith

private lemma Eprod_le_qFact {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    Eprod r ≤ qFact r n :=
  le_of_tendsto (tendsto_qFact_Eprod hr0 hr1)
    (Filter.eventually_atTop.mpr ⟨n, fun _ hm => qFact_antitone hr0 hr1 hm⟩)

/-! ### Part 2: Finite q-Binomial Theorem & Jacobi Triple Product -/

private lemma qBinom_eq_zero_of_lt {q : ℝ} : ∀ {m k : ℕ}, m < k → qBinom q m k = 0
  | 0, _ + 1, _ => rfl
  | m + 1, k + 1, h => by
    have h1 : m < k + 1 := by omega
    have h2 : m < k := by omega
    simp only [qBinom, qBinom_eq_zero_of_lt h1, qBinom_eq_zero_of_lt h2, mul_zero, add_zero]

private lemma qBinom_self (q : ℝ) : ∀ m : ℕ, qBinom q m m = 1
  | 0 => rfl
  | m + 1 => by
    simp only [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self m), Nat.sub_self, pow_zero, one_mul,
      zero_add, qBinom_self q m]

private lemma qBinom_mul_qFact (q : ℝ) :
    ∀ m k : ℕ, k ≤ m → qBinom q m k * qFact q k * qFact q (m - k) = qFact q m
  | 0, 0, _ => by simp [qBinom, qFact]
  | m + 1, 0, _ => by simp [qBinom, qFact]
  | m + 1, k + 1, h => by
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp h) with rfl | hlt
    · simp [qBinom_self, qFact]
    · have hk_le : k ≤ m := by omega
      have hk1_le : k + 1 ≤ m := by omega
      have h1 := qBinom_mul_qFact q m (k + 1) hk1_le
      have h2 := qBinom_mul_qFact q m k hk_le
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      have hpow : q ^ (m - k) * q ^ (k + 1) = q ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      have hfm : qFact q (m + 1) = qFact q m * (1 - q ^ (m + 1)) := by
        simp [qFact, Finset.prod_range_succ]
      have hfk : qFact q (k + 1) = qFact q k * (1 - q ^ (k + 1)) := by
        simp [qFact, Finset.prod_range_succ]
      have hfs : qFact q (m - k) = qFact q (m - (k + 1)) * (1 - q ^ (m - k)) := by
        rw [qFact, qFact, hsub, Finset.prod_range_succ, ← hsub]
      simp only [qBinom, Nat.succ_sub_succ_eq_sub]
      calc (qBinom q m (k + 1) + q ^ (m - k) * qBinom q m k) * qFact q (k + 1) * qFact q (m - k)
          = qBinom q m (k + 1) * qFact q (k + 1) * qFact q (m - (k + 1)) * (1 - q ^ (m - k)) +
            q ^ (m - k) * (qBinom q m k * qFact q k * qFact q (m - k)) * (1 - q ^ (k + 1)) := by
              conv_lhs => rw [add_mul, add_mul]
              congr 1
              · rw [hfs]; ring
              · rw [hfk]; ring
        _ = qFact q m * (1 - q ^ (m - k)) + q ^ (m - k) * qFact q m * (1 - q ^ (k + 1)) := by
              rw [h1, h2]
        _ = qFact q m * (1 - q ^ (m - k) * q ^ (k + 1)) := by ring
        _ = qFact q m * (1 - q ^ (m + 1)) := by rw [hpow]
        _ = qFact q (m + 1) := hfm.symm

private lemma fin_q_binom (q w : ℝ) :
    ∀ m : ℕ, ∏ j ∈ Finset.range m, (1 + w * q ^ j) =
      ∑ k ∈ Finset.range (m + 1), qBinom q m k * q ^ (k * (k - 1) / 2) * w ^ k
  | 0 => by simp [qBinom]
  | m + 1 => by
    rw [Finset.prod_range_succ, fin_q_binom q w m]
    have hsplit : (∑ k ∈ Finset.range (m + 1), qBinom q m k * q ^ (k * (k - 1) / 2) * w ^ k) *
        (1 + w * q ^ m) =
        (∑ k ∈ Finset.range (m + 1), qBinom q m k * q ^ (k * (k - 1) / 2) * w ^ k) +
        (∑ k ∈ Finset.range (m + 1), qBinom q m k * q ^ (k * (k - 1) / 2 + m) * w ^ (k + 1)) := by
      rw [mul_add, mul_one, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add, pow_succ]; ring
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.range (m + 1), qBinom q m k * q ^ (k * (k - 1) / 2) * w ^ k =
        1 + ∑ k ∈ Finset.range m, qBinom q m (k + 1) * q ^ ((k + 1) * k / 2) * w ^ (k + 1) := by
      rw [Finset.sum_range_succ']
      have h0 : qBinom q m 0 = 1 := by cases m <;> rfl
      simp [h0, add_comm]
    have h1' : ∑ k ∈ Finset.range m, qBinom q m (k + 1) * q ^ ((k + 1) * k / 2) * w ^ (k + 1) =
        ∑ k ∈ Finset.range (m + 1), qBinom q m (k + 1) * q ^ ((k + 1) * k / 2) * w ^ (k + 1) := by
      rw [Finset.sum_range_succ, qBinom_eq_zero_of_lt (Nat.lt_succ_self m)]
      simp
    rw [h1, h1', add_assoc, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ', add_comm]
    simp only [qBinom, Nat.zero_sub, mul_zero, Nat.zero_div, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : k * (k - 1) / 2 + m = (m - k) + (k + 1) * k / 2 := by
      have h2k : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ j =>
          have h1 : (j + 1 + 1) * (j + 1) = j * (j + 1) + 2 * (j + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
          simp [mul_comm]
      omega
    rw [hexp, pow_add]
    simp only [Nat.add_sub_cancel]
    ring

private lemma fin_jtp_identity {r z : ℝ} (hr : r ≠ 0) (hz : z ≠ 0) (N : ℕ) :
    ∏ k ∈ Finset.range N, ((1 + z * r ^ (2 * k + 1)) * (1 + z⁻¹ * r ^ (2 * k + 1))) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        qBinom (r ^ 2) (2 * N) (N + n).toNat * z ^ n * r ^ (n.natAbs ^ 2) := by
  let w : ℝ := z * r ^ (1 - 2 * (N : ℤ))
  have hqb := fin_q_binom (r ^ 2) w (2 * N)
  have hfac : r ^ (N ^ 2) * z ^ (-(N : ℤ)) * ∏ j ∈ Finset.range (2 * N), (1 + w * (r ^ 2) ^ j) =
      ∏ k ∈ Finset.range N, ((1 + z * r ^ (2 * k + 1)) * (1 + z⁻¹ * r ^ (2 * k + 1))) := by
    rw [two_mul, Finset.prod_range_add]
    have hupper : ∏ j ∈ Finset.range N, (1 + w * (r ^ 2) ^ (N + j)) =
        ∏ k ∈ Finset.range N, (1 + z * r ^ (2 * k + 1)) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [w]
      have : r ^ (1 - 2 * (N : ℤ)) * (r ^ 2) ^ (N + k) = r ^ (2 * k + 1) := by
        rw [← pow_mul, ← zpow_natCast r, ← zpow_add₀ hr, ← zpow_natCast r]
        congr 1; push_cast; ring
      rw [mul_assoc, this]
    have hlower : r ^ (N ^ 2) * z ^ (-(N : ℤ)) * ∏ j ∈ Finset.range N, (1 + w * (r ^ 2) ^ j) =
        ∏ k ∈ Finset.range N, (1 + z⁻¹ * r ^ (2 * k + 1)) := by
      have hterm : ∀ j ∈ Finset.range N,
          1 + w * (r ^ 2) ^ j =
            (z * r ^ (1 - 2 * (N : ℤ) + 2 * (j : ℤ))) *
              (1 + z⁻¹ * r ^ (2 * (N - 1 - j) + 1)) := by
        intro j hj
        have hjlt : j < N := Finset.mem_range.mp hj
        dsimp only [w]
        have he1 : r ^ (1 - 2 * (N : ℤ)) * (r ^ 2) ^ j = r ^ (1 - 2 * (N : ℤ) + 2 * (j : ℤ)) := by
          rw [← pow_mul, ← zpow_natCast r, ← zpow_add₀ hr]
          norm_cast
        have he2 : r ^ (1 - 2 * (N : ℤ) + 2 * (j : ℤ)) * r ^ (2 * (N - 1 - j) + 1) = 1 := by
          rw [← zpow_natCast r, ← zpow_add₀ hr]
          have hzero : 1 - 2 * (N : ℤ) + 2 * (j : ℤ) + ((2 * (N - 1 - j) + 1 : ℕ) : ℤ) = 0 := by
            omega
          rw [hzero, zpow_zero]
        rw [mul_assoc, he1]
        have : z * r ^ (1 - 2 * (N : ℤ) + 2 * (j : ℤ)) * (z⁻¹ * r ^ (2 * (N - 1 - j) + 1)) = 1 := by
          calc z * r ^ (1 - 2 * (N : ℤ) + 2 * (j : ℤ)) * (z⁻¹ * r ^ (2 * (N - 1 - j) + 1))
              = (z * z⁻¹) * (r ^ (1 - 2 * (N : ℤ) + 2 * (j : ℤ)) * r ^ (2 * (N - 1 - j) + 1)) := by ring
            _ = 1 * 1 := by rw [mul_inv_cancel₀ hz, he2]
            _ = 1 := one_mul 1
        linarith
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      have hprod_pref : r ^ (N ^ 2) * z ^ (-(N : ℤ)) *
          ∏ j ∈ Finset.range N, (z * r ^ (1 - 2 * (N : ℤ) + 2 * (j : ℤ))) = 1 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        have hz1 : z ^ (-(N : ℤ)) * z ^ N = 1 := by
          rw [← zpow_natCast z N, ← zpow_add₀ hz, neg_add_cancel, zpow_zero]
        have hr1 : ∏ j ∈ Finset.range N, r ^ (1 - 2 * (N : ℤ) + 2 * (j : ℤ)) =
            r ^ (∑ j ∈ Finset.range N, (1 - 2 * (N : ℤ) + 2 * (j : ℤ))) := by
          have hgen : ∀ M : ℕ, ∀ f : ℕ → ℤ,
              ∏ j ∈ Finset.range M, r ^ (f j) = r ^ (∑ j ∈ Finset.range M, f j) := by
            intro M f
            induction M with
            | zero => simp
            | succ k ih =>
              rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, zpow_add₀ hr]
          exact hgen N _
        rw [hr1]
        have hsum : ∑ j ∈ Finset.range N, (1 - 2 * (N : ℤ) + 2 * (j : ℤ)) = -((N ^ 2 : ℕ) : ℤ) := by
          have h2 : ∀ M : ℕ, ∑ j ∈ Finset.range M, (2 * (j : ℤ)) = (M : ℤ) * ((M : ℤ) - 1) := by
            intro M
            induction M with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast; ring
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h2 N]
          push_cast; ring
        rw [hsum]
        have hr2 : r ^ (N ^ 2) * r ^ (-((N ^ 2 : ℕ) : ℤ)) = 1 := by
          rw [← zpow_natCast r (N ^ 2), ← zpow_add₀ hr, add_neg_cancel, zpow_zero]
        calc r ^ (N ^ 2) * z ^ (-(N : ℤ)) * (z ^ N * r ^ (-((N ^ 2 : ℕ) : ℤ)))
            = (r ^ (N ^ 2) * r ^ (-((N ^ 2 : ℕ) : ℤ))) * (z ^ (-(N : ℤ)) * z ^ N) := by ring
          _ = 1 * 1 := by rw [hr2, hz1]
          _ = 1 := one_mul 1
      rw [← mul_assoc, hprod_pref, one_mul]
      rw [← Finset.prod_range_reflect (fun k => 1 + z⁻¹ * r ^ (2 * k + 1)) N]
    rw [Finset.prod_mul_distrib, ← hlower, ← hupper]
    ring
  rw [← hfac, hqb, Finset.mul_sum]
  refine Finset.sum_nbij (fun k : ℕ => (k : ℤ) - N) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    dsimp only at h
    omega
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn
    refine ⟨(N + n).toNat, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]; omega
    · dsimp only; omega
  · intro k hk
    have hkn : (N + ((k : ℤ) - N)).toNat = k := by omega
    rw [hkn]
    dsimp only [w]
    rw [mul_pow]
    have hz_comb : z ^ (-(N : ℤ)) * z ^ k = z ^ ((k : ℤ) - N) := by
      rw [← zpow_natCast z k, ← zpow_add₀ hz]
      congr 1; ring
    have hr_comb : r ^ (N ^ 2) * (r ^ 2) ^ (k * (k - 1) / 2) * (r ^ (1 - 2 * (N : ℤ))) ^ k =
        r ^ (((k : ℤ) - N).natAbs ^ 2) := by
      have hev : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        have h : Even (k * (k - 1)) := by
          cases k with
          | zero => simp
          | succ j => simpa [mul_comm] using Nat.even_mul_succ_self j
        rcases h with ⟨t, ht⟩
        omega
      rw [← pow_mul, hev, ← zpow_natCast r (N ^ 2), ← zpow_natCast r (k * (k - 1)),
        ← zpow_natCast (r ^ (1 - 2 * (N : ℤ))) k, ← zpow_mul, ← zpow_add₀ hr, ← zpow_add₀ hr,
        ← zpow_natCast r]
      congr 1
      have hk1 : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
        cases k with
        | zero => simp
        | succ j => push_cast; ring
      have habs : ((((k : ℤ) - N).natAbs ^ 2 : ℕ) : ℤ) = ((k : ℤ) - N) ^ 2 := by
        rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
      rw [hk1, habs]
      push_cast; ring
    calc r ^ (N ^ 2) * z ^ (-(N : ℤ)) *
          (qBinom (r ^ 2) (2 * N) k * (r ^ 2) ^ (k * (k - 1) / 2) *
            (z ^ k * (r ^ (1 - 2 * (N : ℤ))) ^ k))
        = qBinom (r ^ 2) (2 * N) k * (z ^ (-(N : ℤ)) * z ^ k) *
            (r ^ (N ^ 2) * (r ^ 2) ^ (k * (k - 1) / 2) * (r ^ (1 - 2 * (N : ℤ))) ^ k) := by ring
      _ = qBinom (r ^ 2) (2 * N) k * z ^ ((k : ℤ) - N) * r ^ (((k : ℤ) - N).natAbs ^ 2) := by
            rw [hz_comb, hr_comb]

private lemma multipliable_jtp_lhs {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Multipliable (fun k : ℕ => (1 + z * r ^ (2 * k + 1)) * (1 + z⁻¹ * r ^ (2 * k + 1))) := by
  have h1 : Multipliable (fun k : ℕ => 1 + z * r ^ (2 * k + 1)) :=
    Real.multipliable_one_add_of_summable (summable_geom_odd hr0.le hr1 z)
  have h2 : Multipliable (fun k : ℕ => 1 + z⁻¹ * r ^ (2 * k + 1)) :=
    Real.multipliable_one_add_of_summable (summable_geom_odd hr0.le hr1 z⁻¹)
  exact h1.mul h2

private theorem jacobi_triple_product {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz : z ≠ 0) :
    Eprod (r ^ 2) * ∏' k : ℕ, ((1 + z * r ^ (2 * k + 1)) * (1 + z⁻¹ * r ^ (2 * k + 1))) =
      ∑' n : ℤ, z ^ n * r ^ (n.natAbs ^ 2) := by
  have hr2_0 : 0 < r ^ 2 := by positivity
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hEpos : 0 < Eprod (r ^ 2) := Eprod_pos hr2_0.le hr2_1
  let f : ℕ → ℤ → ℝ := fun N n =>
    if n ∈ Finset.Icc (-(N : ℤ)) N then
      qBinom (r ^ 2) (2 * N) (N + n).toNat * z ^ n * r ^ (n.natAbs ^ 2)
    else 0
  have hsum_f : ∀ N : ℕ, ∑' n : ℤ, f N n =
      ∏ k ∈ Finset.range N, ((1 + z * r ^ (2 * k + 1)) * (1 + z⁻¹ * r ^ (2 * k + 1))) := by
    intro N
    rw [fin_jtp_identity hr0.ne' hz N, tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) fun n hn => if_neg hn]
    exact Finset.sum_congr rfl fun n hn => if_pos hn
  have hbound_qBinom : ∀ N : ℕ, ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
      0 ≤ qBinom (r ^ 2) (2 * N) (N + n).toNat ∧
      qBinom (r ^ 2) (2 * N) (N + n).toNat ≤ (Eprod (r ^ 2) ^ 2)⁻¹ := by
    intro N n hn
    simp only [Finset.mem_Icc] at hn
    set k := (N + n).toNat
    have hk_le : k ≤ 2 * N := by omega
    have hmul := qBinom_mul_qFact (r ^ 2) (2 * N) k hk_le
    have hfk : 0 < qFact (r ^ 2) k := qFact_pos hr2_0.le hr2_1 k
    have hfnk : 0 < qFact (r ^ 2) (2 * N - k) := qFact_pos hr2_0.le hr2_1 (2 * N - k)
    have hf2N : 0 < qFact (r ^ 2) (2 * N) := qFact_pos hr2_0.le hr2_1 (2 * N)
    have hqb_eq : qBinom (r ^ 2) (2 * N) k =
        qFact (r ^ 2) (2 * N) / (qFact (r ^ 2) k * qFact (r ^ 2) (2 * N - k)) := by
      rw [eq_div_iff (mul_pos hfk hfnk).ne']
      linarith
    rw [hqb_eq]
    constructor
    · positivity
    · have h1 : qFact (r ^ 2) (2 * N) ≤ 1 := qFact_le_one hr2_0.le hr2_1 (2 * N)
      have h2 : Eprod (r ^ 2) ≤ qFact (r ^ 2) k := Eprod_le_qFact hr2_0.le hr2_1 k
      have h3 : Eprod (r ^ 2) ≤ qFact (r ^ 2) (2 * N - k) :=
        Eprod_le_qFact hr2_0.le hr2_1 (2 * N - k)
      have h4 : Eprod (r ^ 2) ^ 2 ≤ qFact (r ^ 2) k * qFact (r ^ 2) (2 * N - k) := by
        rw [sq]; exact mul_le_mul h2 h3 hEpos.le hfk.le
      calc qFact (r ^ 2) (2 * N) / (qFact (r ^ 2) k * qFact (r ^ 2) (2 * N - k))
          ≤ 1 / (Eprod (r ^ 2) ^ 2) :=
            div_le_div₀ zero_le_one h1 (by positivity) h4
        _ = (Eprod (r ^ 2) ^ 2)⁻¹ := one_div _
  have h_dom : Summable (fun n : ℤ => (Eprod (r ^ 2) ^ 2)⁻¹ * ‖z ^ n * r ^ (n.natAbs ^ 2)‖) :=
    (summable_norm_zpow_mul_pow_sq hr0 hr1 hz).mul_left _
  have h_ptwise : ∀ n : ℤ,
      Tendsto (fun N => f N n) atTop (𝓝 ((Eprod (r ^ 2))⁻¹ * (z ^ n * r ^ (n.natAbs ^ 2)))) := by
    intro n
    have h_ev : ∀ᶠ N in atTop, f N n =
        (qFact (r ^ 2) (2 * N) /
          (qFact (r ^ 2) (N + n).toNat * qFact (r ^ 2) (N - n).toNat)) *
          (z ^ n * r ^ (n.natAbs ^ 2)) := by
      filter_upwards [Filter.eventually_ge_atTop n.natAbs] with N hN
      have hmem : n ∈ Finset.Icc (-(N : ℤ)) N := by
        simp only [Finset.mem_Icc]; omega
      have hk_le : (N + n).toNat ≤ 2 * N := by omega
      have hsub : 2 * N - (N + n).toNat = (N - n).toNat := by omega
      have hmul := qBinom_mul_qFact (r ^ 2) (2 * N) (N + n).toNat hk_le
      rw [hsub] at hmul
      have hfk : 0 < qFact (r ^ 2) (N + n).toNat := qFact_pos hr2_0.le hr2_1 _
      have hfnk : 0 < qFact (r ^ 2) (N - n).toNat := qFact_pos hr2_0.le hr2_1 _
      have hqb_eq : qBinom (r ^ 2) (2 * N) (N + n).toNat =
          qFact (r ^ 2) (2 * N) /
            (qFact (r ^ 2) (N + n).toNat * qFact (r ^ 2) (N - n).toNat) := by
        rw [eq_div_iff (mul_pos hfk hfnk).ne']
        linarith
      simp only [f, if_pos hmem, hqb_eq, mul_assoc]
    refine Tendsto.congr' (h_ev.mono fun _ h => h.symm) ?_
    have hq_t := tendsto_qFact_Eprod hr2_0.le hr2_1
    have ht1 : Tendsto (fun N : ℕ => qFact (r ^ 2) (2 * N)) atTop (𝓝 (Eprod (r ^ 2))) :=
      hq_t.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have ht2 : Tendsto (fun N : ℕ => qFact (r ^ 2) (N + n).toNat) atTop (𝓝 (Eprod (r ^ 2))) :=
      hq_t.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + n.natAbs, fun a ha => by omega⟩)
    have ht3 : Tendsto (fun N : ℕ => qFact (r ^ 2) (N - n).toNat) atTop (𝓝 (Eprod (r ^ 2))) :=
      hq_t.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + n.natAbs, fun a ha => by omega⟩)
    have hdiv : Tendsto (fun N : ℕ => qFact (r ^ 2) (2 * N) /
        (qFact (r ^ 2) (N + n).toNat * qFact (r ^ 2) (N - n).toNat)) atTop
        (𝓝 (Eprod (r ^ 2) / (Eprod (r ^ 2) * Eprod (r ^ 2)))) :=
      ht1.div (ht2.mul ht3) (mul_ne_zero hEpos.ne' hEpos.ne')
    have hsimp : Eprod (r ^ 2) / (Eprod (r ^ 2) * Eprod (r ^ 2)) = (Eprod (r ^ 2))⁻¹ := by
      field_simp
    rw [hsimp] at hdiv
    exact hdiv.mul_const _
  have h_bound : ∀ᶠ N in atTop, ∀ n : ℤ,
      ‖f N n‖ ≤ (Eprod (r ^ 2) ^ 2)⁻¹ * ‖z ^ n * r ^ (n.natAbs ^ 2)‖ := by
    refine Filter.Eventually.of_forall fun N n => ?_
    dsimp only [f]
    split_ifs with hn
    · obtain ⟨h0, hle⟩ := hbound_qBinom N n hn
      rw [mul_assoc, norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    · rw [norm_zero]
      positivity
  have h_lim_sum : Tendsto (fun N => ∑' n : ℤ, f N n) atTop
      (𝓝 (∑' n : ℤ, (Eprod (r ^ 2))⁻¹ * (z ^ n * r ^ (n.natAbs ^ 2)))) :=
    tendsto_tsum_of_dominated_convergence h_dom h_ptwise h_bound
  have h_lim_prod : Tendsto (fun N => ∑' n : ℤ, f N n) atTop
      (𝓝 (∏' k : ℕ, ((1 + z * r ^ (2 * k + 1)) * (1 + z⁻¹ * r ^ (2 * k + 1))))) := by
    simp_rw [hsum_f]
    exact (multipliable_jtp_lhs hr0 hr1).hasProd.tendsto_prod_nat
  have heq := tendsto_nhds_unique h_lim_prod h_lim_sum
  rw [tsum_mul_left] at heq
  rw [heq, ← mul_assoc, mul_inv_cancel₀ hEpos.ne', one_mul]

/-! ### Part 2b: Corollaries of Jacobi Triple Product -/

private lemma multipliable_one_add_odd {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Multipliable (fun k : ℕ => 1 + r ^ (2 * k + 1)) := by
  have h := Real.multipliable_one_add_of_summable (summable_geom_odd hr0.le hr1 1)
  exact h.congr fun k => by ring

private lemma multipliable_one_sub_odd {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Multipliable (fun k : ℕ => 1 - r ^ (2 * k + 1)) := by
  have h := Real.multipliable_one_add_of_summable (summable_geom_odd hr0.le hr1 (-1))
  exact h.congr fun k => by ring

private lemma tprod_one_add_odd_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < ∏' k : ℕ, (1 + r ^ (2 * k + 1)) := by
  have hsum : Summable (fun k : ℕ => Real.log (1 + r ^ (2 * k + 1))) :=
    (Real.summable_log_one_add_of_summable (summable_geom_odd hr0.le hr1 1)).congr fun k => by
      ring_nf
  have hpos : ∀ k : ℕ, 0 < 1 + r ^ (2 * k + 1) := fun k => by positivity
  rw [← Real.rexp_tsum_eq_tprod hpos hsum]
  exact Real.exp_pos _

private lemma tprod_one_sub_odd_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < ∏' k : ℕ, (1 - r ^ (2 * k + 1)) := by
  have hsum : Summable (fun k : ℕ => Real.log (1 - r ^ (2 * k + 1))) :=
    (Real.summable_log_one_add_of_summable (summable_geom_odd hr0.le hr1 (-1))).congr fun k => by
      ring_nf
  have hpos : ∀ k : ℕ, 0 < 1 - r ^ (2 * k + 1) := fun k => by
    have : r ^ (2 * k + 1) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
    linarith
  rw [← Real.rexp_tsum_eq_tprod hpos hsum]
  exact Real.exp_pos _

private lemma θ₃_eq_prod {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    θ₃ r = Eprod (r ^ 2) * (∏' k : ℕ, (1 + r ^ (2 * k + 1))) ^ 2 := by
  have h := jacobi_triple_product hr0 hr1 one_ne_zero
  simp only [one_zpow, one_mul, inv_one] at h
  rw [θ₃, ← h]
  congr 1
  rw [sq, ← (multipliable_one_add_odd hr0 hr1).tprod_mul (multipliable_one_add_odd hr0 hr1)]

private lemma θ₄_eq_prod {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    θ₄ r = Eprod (r ^ 2) * (∏' k : ℕ, (1 - r ^ (2 * k + 1))) ^ 2 := by
  have h := jacobi_triple_product hr0 hr1 (by norm_num : (-1 : ℝ) ≠ 0)
  have hsimp : (fun k : ℕ => (1 + -1 * r ^ (2 * k + 1)) * (1 + (-1 : ℝ)⁻¹ * r ^ (2 * k + 1))) =
      fun k : ℕ => (1 - r ^ (2 * k + 1)) * (1 - r ^ (2 * k + 1)) := by
    ext k; ring
  rw [hsimp] at h
  rw [θ₄, ← h]
  congr 1
  rw [sq, ← (multipliable_one_sub_odd hr0 hr1).tprod_mul (multipliable_one_sub_odd hr0 hr1)]

private lemma θ₃_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < θ₃ r := by
  rw [θ₃_eq_prod hr0 hr1]
  have h1 := Eprod_pos (by positivity : (0 : ℝ) ≤ r ^ 2) (by nlinarith)
  have h2 := tprod_one_add_odd_pos hr0 hr1
  positivity

private lemma θ₄_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < θ₄ r := by
  rw [θ₄_eq_prod hr0 hr1]
  have h1 := Eprod_pos (by positivity : (0 : ℝ) ≤ r ^ 2) (by nlinarith)
  have h2 := tprod_one_sub_odd_pos hr0 hr1
  positivity

private lemma A_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < A r := by
  rw [A, (multipliable_one_add_odd hr0 hr1).tprod_div₀ (multipliable_one_sub_odd hr0 hr1)
    (tprod_one_sub_odd_pos hr0 hr1).ne']
  exact div_pos (tprod_one_add_odd_pos hr0 hr1) (tprod_one_sub_odd_pos hr0 hr1)

private lemma A_sq_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    A r ^ 2 = θ₃ r / θ₄ r := by
  rw [A, (multipliable_one_add_odd hr0 hr1).tprod_div₀ (multipliable_one_sub_odd hr0 hr1)
    (tprod_one_sub_odd_pos hr0 hr1).ne', θ₃_eq_prod hr0 hr1, θ₄_eq_prod hr0 hr1]
  have hE : Eprod (r ^ 2) ≠ 0 := (Eprod_pos (by positivity : (0 : ℝ) ≤ r ^ 2) (by nlinarith)).ne'
  field_simp

private lemma multipliable_one_add_even {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Multipliable (fun k : ℕ => 1 + r ^ (2 * (k + 1))) := by
  have h := Real.multipliable_one_add_of_summable
    (summable_geom_shift (by positivity : (0 : ℝ) ≤ r ^ 2) (by nlinarith) 1)
  refine h.congr fun k => ?_
  rw [one_mul, ← pow_mul]

private lemma θ₂_of_eq_prod {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    θ₂_of s = 2 * s * Eprod (s ^ 8) * (∏' k : ℕ, (1 + (s ^ 4) ^ (2 * (k + 1)))) ^ 2 := by
  set q := s ^ 4
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
  have hjtp := jacobi_triple_product hq0 hq1 hq0.ne'
  have hrhs : s * ∑' n : ℤ, q ^ n * q ^ (n.natAbs ^ 2) = θ₂_of s := by
    rw [← tsum_mul_left, θ₂_of]
    congr 1; ext n
    have hq_eq : q ^ n * q ^ (n.natAbs ^ 2) = s ^ (4 * n + 4 * (n.natAbs ^ 2 : ℤ)) := by
      rw [← zpow_natCast q, ← zpow_add₀ hq0.ne']
      dsimp only [q]
      rw [← zpow_natCast s 4, ← zpow_mul]
      congr 1; push_cast; ring
    rw [hq_eq, ← zpow_natCast s ((2 * n + 1).natAbs ^ 2), mul_comm s, ← zpow_add_one₀ hs0.ne']
    congr 1
    have h1 : (n.natAbs : ℤ) ^ 2 = n ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    have h2 : ((2 * n + 1).natAbs ^ 2 : ℕ) = ((2 * n + 1) ^ 2 : ℤ) := by
      rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    rw [h1, h2]; ring
  have hm1 : Multipliable (fun k : ℕ => 1 + q * q ^ (2 * k + 1)) := by
    refine (multipliable_one_add_even hq0 hq1).congr fun k => ?_
    rw [← pow_succ', show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  have hm2 : Multipliable (fun k : ℕ => 1 + q⁻¹ * q ^ (2 * k + 1)) := by
    have h := Real.multipliable_one_add_of_summable
      (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ q ^ 2) (by nlinarith))
    refine h.congr fun k => ?_
    rw [← pow_mul, pow_succ', ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
  have hp1 : (∏' k : ℕ, (1 + q * q ^ (2 * k + 1))) = ∏' k : ℕ, (1 + q ^ (2 * (k + 1))) := by
    congr 1; ext k; rw [← pow_succ', show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  have hp2 : (∏' k : ℕ, (1 + q⁻¹ * q ^ (2 * k + 1))) = 2 * ∏' k : ℕ, (1 + q ^ (2 * (k + 1))) := by
    have ht1 : Tendsto (fun N => ∏ k ∈ Finset.range (N + 1), (1 + q⁻¹ * q ^ (2 * k + 1)))
        atTop (𝓝 (∏' k : ℕ, (1 + q⁻¹ * q ^ (2 * k + 1)))) :=
      hm2.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
    have ht2 : Tendsto (fun N => 2 * ∏ k ∈ Finset.range N, (1 + q ^ (2 * (k + 1))))
        atTop (𝓝 (2 * ∏' k : ℕ, (1 + q ^ (2 * (k + 1))))) :=
      ((multipliable_one_add_even hq0 hq1).hasProd.tendsto_prod_nat).const_mul 2
    have heq_fin : ∀ N : ℕ,
        ∏ k ∈ Finset.range (N + 1), (1 + q⁻¹ * q ^ (2 * k + 1)) =
          2 * ∏ k ∈ Finset.range N, (1 + q ^ (2 * (k + 1))) := by
      intro N
      rw [Finset.prod_range_succ']
      have h0 : 1 + q⁻¹ * q ^ (2 * 0 + 1) = 2 := by
        simp [inv_mul_cancel₀ hq0.ne']; norm_num
      rw [h0, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
    simp_rw [heq_fin] at ht1
    exact tendsto_nhds_unique ht1 ht2
  rw [← hrhs, ← hjtp, hm1.tprod_mul hm2, hp1, hp2]
  have hq2 : q ^ 2 = s ^ 8 := by dsimp only [q]; ring
  rw [hq2]
  ring

private lemma θ₂_of_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < θ₂_of s := by
  rw [θ₂_of_eq_prod hs0 hs1]
  have hE := Eprod_pos (by positivity : (0 : ℝ) ≤ s ^ 8) (pow_lt_one₀ hs0.le hs1 (by norm_num))
  have hq0 : 0 < s ^ 4 := by positivity
  have hq1 : s ^ 4 < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
  have hp : 0 < ∏' k : ℕ, (1 + (s ^ 4) ^ (2 * (k + 1))) := by
    have hsum : Summable (fun k : ℕ => Real.log (1 + (s ^ 4) ^ (2 * (k + 1)))) := by
      have h := Real.summable_log_one_add_of_summable
        (summable_geom_shift (by positivity : (0 : ℝ) ≤ (s ^ 4) ^ 2) (by nlinarith) 1)
      refine h.congr fun k => ?_
      rw [one_mul, ← pow_mul]
    rw [← Real.rexp_tsum_eq_tprod (fun k => by positivity) hsum]
    exact Real.exp_pos _
  positivity

private lemma tprod_jacobi_cancel {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∏' k : ℕ, (1 + q ^ (2 * (k + 1)))) * (∏' k : ℕ, (1 + q ^ (2 * k + 1))) *
      (∏' k : ℕ, (1 - q ^ (2 * k + 1))) = 1 := by
  have hm1 := multipliable_one_add_even hq0 hq1
  have hm2 := multipliable_one_add_odd hq0 hq1
  have hm3 := multipliable_one_sub_odd hq0 hq1
  have hq2_0 : 0 ≤ q ^ 2 := by positivity
  have hq2_1 : q ^ 2 < 1 := by nlinarith
  have hEpos := Eprod_pos hq2_0 hq2_1
  have hfin : ∀ N : ℕ,
      (∏ k ∈ Finset.range N, (1 + q ^ (2 * (k + 1)))) *
      (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1))) *
      (∏ k ∈ Finset.range N, (1 - q ^ (2 * k + 1))) *
      qFact (q ^ 2) N = qFact (q ^ 2) (2 * N) := by
    intro N
    induction N with
    | zero => simp [qFact]
    | succ n ih =>
      have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      simp only [qFact, Finset.prod_range_succ, h2n] at ih ⊢
      have h1 : (1 - (q ^ 2) ^ (2 * n + 1)) * (1 - (q ^ 2) ^ (2 * n + 1 + 1)) =
          (1 + q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 1)) *
            (1 - (q ^ 2) ^ (n + 1)) := by
        have ha : (q ^ 2) ^ (2 * n + 1) = (q ^ (2 * n + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul]; ring_nf
        have hb : (q ^ 2) ^ (2 * n + 1 + 1) = (q ^ (2 * (n + 1))) ^ 2 := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        have hc : (q ^ 2) ^ (n + 1) = q ^ (2 * (n + 1)) := by rw [← pow_mul]
        rw [ha, hb, hc]; ring
      calc (∏ x ∈ Finset.range n, (1 + q ^ (2 * (x + 1)))) * (1 + q ^ (2 * (n + 1))) *
            ((∏ x ∈ Finset.range n, (1 + q ^ (2 * x + 1))) * (1 + q ^ (2 * n + 1))) *
            ((∏ x ∈ Finset.range n, (1 - q ^ (2 * x + 1))) * (1 - q ^ (2 * n + 1))) *
            ((∏ x ∈ Finset.range n, (1 - (q ^ 2) ^ (x + 1))) * (1 - (q ^ 2) ^ (n + 1)))
          = ((∏ x ∈ Finset.range n, (1 + q ^ (2 * (x + 1)))) *
             (∏ x ∈ Finset.range n, (1 + q ^ (2 * x + 1))) *
             (∏ x ∈ Finset.range n, (1 - q ^ (2 * x + 1))) *
             (∏ x ∈ Finset.range n, (1 - (q ^ 2) ^ (x + 1)))) *
            ((1 + q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1)) * (1 - q ^ (2 * n + 1)) *
             (1 - (q ^ 2) ^ (n + 1))) := by ring
        _ = (∏ x ∈ Finset.range (2 * n), (1 - (q ^ 2) ^ (x + 1))) *
            ((1 - (q ^ 2) ^ (2 * n + 1)) * (1 - (q ^ 2) ^ (2 * n + 1 + 1))) := by rw [ih, h1]
        _ = (∏ x ∈ Finset.range (2 * n), (1 - (q ^ 2) ^ (x + 1))) *
            (1 - (q ^ 2) ^ (2 * n + 1)) * (1 - (q ^ 2) ^ (2 * n + 1 + 1)) := by ring
  have ht1 : Tendsto (fun N =>
      (∏ k ∈ Finset.range N, (1 + q ^ (2 * (k + 1)))) *
      (∏ k ∈ Finset.range N, (1 + q ^ (2 * k + 1))) *
      (∏ k ∈ Finset.range N, (1 - q ^ (2 * k + 1))) *
      qFact (q ^ 2) N) atTop
      (𝓝 ((∏' k : ℕ, (1 + q ^ (2 * (k + 1)))) *
          (∏' k : ℕ, (1 + q ^ (2 * k + 1))) *
          (∏' k : ℕ, (1 - q ^ (2 * k + 1))) * Eprod (q ^ 2))) :=
    ((hm1.hasProd.tendsto_prod_nat.mul hm2.hasProd.tendsto_prod_nat).mul
      hm3.hasProd.tendsto_prod_nat).mul (tendsto_qFact_Eprod hq2_0 hq2_1)
  have ht2 : Tendsto (fun N => qFact (q ^ 2) (2 * N)) atTop (𝓝 (Eprod (q ^ 2))) :=
    (tendsto_qFact_Eprod hq2_0 hq2_1).comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  simp_rw [hfin] at ht1
  have heq := tendsto_nhds_unique ht1 ht2
  exact mul_right_cancel₀ hEpos.ne' (by linarith)

private lemma θ₂_mul_θ₃_mul_θ₄ {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    θ₂_of s * θ₃ (s ^ 4) * θ₄ (s ^ 4) = 2 * s * Eprod (s ^ 8) ^ 3 := by
  set q := s ^ 4
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
  rw [θ₂_of_eq_prod hs0 hs1, θ₃_eq_prod hq0 hq1, θ₄_eq_prod hq0 hq1]
  have hq2 : q ^ 2 = s ^ 8 := by dsimp only [q]; ring
  rw [hq2]
  have hc := tprod_jacobi_cancel hq0 hq1
  calc 2 * s * Eprod (s ^ 8) * (∏' k : ℕ, (1 + q ^ (2 * (k + 1)))) ^ 2 *
        (Eprod (s ^ 8) * (∏' k : ℕ, (1 + q ^ (2 * k + 1))) ^ 2) *
        (Eprod (s ^ 8) * (∏' k : ℕ, (1 - q ^ (2 * k + 1))) ^ 2)
      = 2 * s * Eprod (s ^ 8) ^ 3 *
          ((∏' k : ℕ, (1 + q ^ (2 * (k + 1)))) * (∏' k : ℕ, (1 + q ^ (2 * k + 1))) *
            (∏' k : ℕ, (1 - q ^ (2 * k + 1)))) ^ 2 := by ring
    _ = 2 * s * Eprod (s ^ 8) ^ 3 := by rw [hc, one_pow, mul_one]

private lemma euler_pentagonal {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Eprod (r ^ 2) = ∑' n : ℤ, (-1 : ℝ) ^ n * r ^ (n * (3 * n - 1)).toNat := by
  have hr3_0 : 0 < r ^ 3 := by positivity
  have hr3_1 : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hjtp := jacobi_triple_product hr3_0 hr3_1 (neg_ne_zero.mpr hr0.ne')
  have hlhs : Eprod ((r ^ 3) ^ 2) *
      ∏' k : ℕ, ((1 + (-r) * (r ^ 3) ^ (2 * k + 1)) * (1 + (-r)⁻¹ * (r ^ 3) ^ (2 * k + 1))) =
      Eprod (r ^ 2) := by
    have hm := multipliable_jtp_lhs (z := -r) hr3_0 hr3_1
    have hr6_0 : 0 ≤ (r ^ 3) ^ 2 := by positivity
    have hr6_1 : (r ^ 3) ^ 2 < 1 := by nlinarith
    have hr2_0 : 0 ≤ r ^ 2 := by positivity
    have hr2_1 : r ^ 2 < 1 := by nlinarith
    have hfin : ∀ N : ℕ,
        qFact ((r ^ 3) ^ 2) N *
        ∏ k ∈ Finset.range N,
          ((1 + (-r) * (r ^ 3) ^ (2 * k + 1)) * (1 + (-r)⁻¹ * (r ^ 3) ^ (2 * k + 1))) =
        qFact (r ^ 2) (3 * N) := by
      intro N
      induction N with
      | zero => simp [qFact]
      | succ n ih =>
        have h3n : 3 * (n + 1) = (3 * n + 1 + 1) + 1 := by omega
        rw [Finset.prod_range_succ]
        simp only [qFact, Finset.prod_range_succ, h3n] at ih ⊢
        have hstep : (1 - ((r ^ 3) ^ 2) ^ (n + 1)) *
            ((1 + (-r) * (r ^ 3) ^ (2 * n + 1)) * (1 + (-r)⁻¹ * (r ^ 3) ^ (2 * n + 1))) =
            (1 - (r ^ 2) ^ (3 * n + 1)) * (1 - (r ^ 2) ^ (3 * n + 1 + 1)) *
              (1 - (r ^ 2) ^ (3 * n + 1 + 1 + 1)) := by
          have ha : ((r ^ 3) ^ 2) ^ (n + 1) = (r ^ 2) ^ (3 * n + 1 + 1 + 1) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
          have hb : (-r) * (r ^ 3) ^ (2 * n + 1) = -(r ^ 2) ^ (3 * n + 1 + 1) := by
            rw [neg_mul, ← pow_mul, ← pow_mul, ← pow_succ']; congr 2; ring
          have hc : (-r)⁻¹ * (r ^ 3) ^ (2 * n + 1) = -(r ^ 2) ^ (3 * n + 1) := by
            rw [inv_neg, neg_mul, ← pow_mul, ← pow_mul]
            have h3 : 3 * (2 * n + 1) = (2 * (3 * n + 1)) + 1 := by ring
            rw [h3, pow_succ', ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
          rw [ha, hb, hc]; ring
        calc (∏ x ∈ Finset.range n, (1 - ((r ^ 3) ^ 2) ^ (x + 1))) * (1 - ((r ^ 3) ^ 2) ^ (n + 1)) *
              ((∏ x ∈ Finset.range n,
                ((1 + (-r) * (r ^ 3) ^ (2 * x + 1)) * (1 + (-r)⁻¹ * (r ^ 3) ^ (2 * x + 1)))) *
               ((1 + (-r) * (r ^ 3) ^ (2 * n + 1)) * (1 + (-r)⁻¹ * (r ^ 3) ^ (2 * n + 1))))
            = ((∏ x ∈ Finset.range n, (1 - ((r ^ 3) ^ 2) ^ (x + 1))) *
                ∏ x ∈ Finset.range n,
                  ((1 + (-r) * (r ^ 3) ^ (2 * x + 1)) * (1 + (-r)⁻¹ * (r ^ 3) ^ (2 * x + 1)))) *
              ((1 - ((r ^ 3) ^ 2) ^ (n + 1)) *
                ((1 + (-r) * (r ^ 3) ^ (2 * n + 1)) * (1 + (-r)⁻¹ * (r ^ 3) ^ (2 * n + 1)))) := by ring
          _ = (∏ x ∈ Finset.range (3 * n), (1 - (r ^ 2) ^ (x + 1))) *
              ((1 - (r ^ 2) ^ (3 * n + 1)) * (1 - (r ^ 2) ^ (3 * n + 1 + 1)) *
                (1 - (r ^ 2) ^ (3 * n + 1 + 1 + 1))) := by rw [ih, hstep]
          _ = (∏ x ∈ Finset.range (3 * n), (1 - (r ^ 2) ^ (x + 1))) *
              (1 - (r ^ 2) ^ (3 * n + 1)) * (1 - (r ^ 2) ^ (3 * n + 1 + 1)) *
              (1 - (r ^ 2) ^ (3 * n + 1 + 1 + 1)) := by ring
    have ht1 := (tendsto_qFact_Eprod hr6_0 hr6_1).mul hm.hasProd.tendsto_prod_nat
    have ht2 : Tendsto (fun N : ℕ => qFact (r ^ 2) (3 * N)) atTop (𝓝 (Eprod (r ^ 2))) :=
      (tendsto_qFact_Eprod hr2_0 hr2_1).comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    simp_rw [hfin] at ht1
    exact tendsto_nhds_unique ht1 ht2
  rw [← hlhs, hjtp]
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  congr 1; ext n
  simp only [Equiv.neg_apply, Int.natAbs_neg]
  have hneg : (-r) ^ (-n) = (-1 : ℝ) ^ n * r ^ (-n) := by
    have : -r = (-1 : ℝ) * r := by ring
    rw [this, mul_zpow]
    have h1 : (-1 : ℝ) ^ (-n) = (-1 : ℝ) ^ n := by
      rw [zpow_neg]
      have : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
        norm_num
      exact (eq_inv_of_mul_eq_one_left this).symm
    rw [h1]
  rw [hneg, mul_assoc]
  congr 1
  rw [← zpow_natCast (r ^ 3), ← zpow_natCast r 3, ← zpow_mul, ← zpow_add₀ hr0.ne',
    ← zpow_natCast r]
  congr 1
  have hsq : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hnn : 0 ≤ n * (3 * n - 1) := by
    have h : n ≤ -1 ∨ n = 0 ∨ 1 ≤ n := by omega
    rcases h with h | rfl | h <;> nlinarith
  rw [Int.toNat_of_nonneg hnn, hsq]
  ring

/-! ### Part 3: 1D Poisson Summation & Modular Transformations -/

private lemma θ₃_poisson {t : ℝ} (ht : 0 < t) :
    θ₃ (Real.exp (-Real.pi * t)) = (Real.sqrt t)⁻¹ * θ₃ (Real.exp (-Real.pi / t)) := by
  have hp := Real.tsum_exp_neg_mul_int_sq ht
  have hcast : ∀ n : ℤ, ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    intro n
    rw [Nat.cast_pow]
    have h1 : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [h1, sq_abs]
  have hlhs : θ₃ (Real.exp (-Real.pi * t)) = ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2) := by
    rw [θ₃]; congr 1; ext n
    rw [← Real.exp_nat_mul, hcast]; ring_nf
  have hrhs : θ₃ (Real.exp (-Real.pi / t)) = ∑' n : ℤ, Real.exp (-Real.pi / t * (n : ℝ) ^ 2) := by
    rw [θ₃]; congr 1; ext n
    rw [← Real.exp_nat_mul, hcast]; ring_nf
  rw [hlhs, hrhs, hp, one_div, Real.sqrt_eq_rpow]

private lemma tsum_int_even_add_odd {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' k : ℤ, f (2 * k)) + ∑' k : ℤ, f (2 * k + 1) := by
  let S : Set ℤ := {n : ℤ | n % 2 = 0}
  rw [← hf.tsum_subtype_add_tsum_subtype_compl S]
  congr 1
  · let e : ℤ ≃ S :=
      { toFun := fun k => ⟨2 * k, by simp [S]⟩
        invFun := fun x => x.1 / 2
        left_inv := fun k => by dsimp; omega
        right_inv := fun ⟨x, hx⟩ => by ext; dsimp; simp [S] at hx; omega }
    exact (e.tsum_eq (fun x => f x.1)).symm
  · let e : ℤ ≃ (Sᶜ : Set ℤ) :=
      { toFun := fun k => ⟨2 * k + 1, by simp [S]⟩
        invFun := fun x => (x.1 - 1) / 2
        left_inv := fun k => by dsimp; omega
        right_inv := fun ⟨x, hx⟩ => by ext; dsimp; simp [S] at hx; omega }
    exact (e.tsum_eq (fun x => f x.1)).symm

private lemma θ₂_of_eq_θ₃_sub {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    θ₂_of s = θ₃ s - θ₃ (s ^ 4) := by
  have h := tsum_int_even_add_odd (summable_θ₃ hs0 hs1)
  have hev : (∑' k : ℤ, s ^ ((2 * k).natAbs ^ 2)) = θ₃ (s ^ 4) := by
    rw [θ₃]; congr 1; ext k
    rw [← pow_mul]; congr 1
    have : (2 * k).natAbs = 2 * k.natAbs := by omega
    rw [this]; ring
  rw [← θ₃, hev, ← θ₂_of] at h
  linarith

private lemma θ₄_eq_two_mul_θ₃_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    θ₄ r = 2 * θ₃ (r ^ 4) - θ₃ r := by
  have h := tsum_int_even_add_odd (summable_θ₄ hr0 hr1)
  have hev : (∑' k : ℤ, (-1 : ℝ) ^ (2 * k) * r ^ ((2 * k).natAbs ^ 2)) = θ₃ (r ^ 4) := by
    rw [θ₃]; congr 1; ext k
    have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [zpow_mul]; norm_num
    rw [h1, one_mul, ← pow_mul]; congr 1
    have : (2 * k).natAbs = 2 * k.natAbs := by omega
    rw [this]; ring
  have hodd : (∑' k : ℤ, (-1 : ℝ) ^ (2 * k + 1) * r ^ ((2 * k + 1).natAbs ^ 2)) = -θ₂_of r := by
    rw [θ₂_of, ← tsum_neg]; congr 1; ext k
    have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [h1]; ring
  rw [← θ₄, hev, hodd] at h
  have h2 := θ₂_of_eq_θ₃_sub hr0 hr1
  linarith

private lemma θ₄_poisson {t : ℝ} (ht : 0 < t) :
    θ₄ (Real.exp (-Real.pi * t)) = (Real.sqrt t)⁻¹ * θ₂_of (Real.exp (-Real.pi / (4 * t))) := by
  have hr0 : 0 < Real.exp (-Real.pi * t) := Real.exp_pos _
  have hr1 : Real.exp (-Real.pi * t) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have hs0 : 0 < Real.exp (-Real.pi / (4 * t)) := Real.exp_pos _
  have hs1 : Real.exp (-Real.pi / (4 * t)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < 4 * t := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) this
  have hpow1 : (Real.exp (-Real.pi * t)) ^ 4 = Real.exp (-Real.pi * (4 * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpow2 : (Real.exp (-Real.pi / (4 * t))) ^ 4 = Real.exp (-Real.pi / t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  rw [θ₄_eq_two_mul_θ₃_sub hr0 hr1, hpow1, θ₃_poisson (by positivity : 0 < 4 * t),
    θ₃_poisson ht, θ₂_of_eq_θ₃_sub hs0 hs1, hpow2]
  have hsq : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  rw [hsq]
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp

private lemma θ₂_poisson {t : ℝ} (ht : 0 < t) :
    θ₂_of (Real.exp (-Real.pi * t / 4)) = (Real.sqrt t)⁻¹ * θ₄ (Real.exp (-Real.pi / t)) := by
  have h := θ₄_poisson (inv_pos.mpr ht)
  have h1 : -Real.pi * t⁻¹ = -Real.pi / t := by ring
  have h2 : -Real.pi / (4 * t⁻¹) = -Real.pi * t / 4 := by field_simp
  have h3 : (Real.sqrt t⁻¹)⁻¹ = Real.sqrt t := by
    rw [Real.sqrt_inv, inv_inv]
  rw [h1, h2, h3] at h
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [h, ← mul_assoc, inv_mul_cancel₀ hst, one_mul]

/-! ### Part 4: Schröter's Degree-11 Identity via 3 Exact Lattice Bijections -/

private lemma summable_prod_norm_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + 11 * p.2.natAbs ^ 2)) := by
  have h1 : Summable (fun m : ℤ => ‖q ^ (m.natAbs ^ 2)‖) := by
    simpa [Real.norm_of_nonneg (pow_nonneg hq0.le _)] using summable_θ₃ hq0 hq1
  have h2 : Summable (fun n : ℤ => ‖(q ^ 11) ^ (n.natAbs ^ 2)‖) := by
    have hq11_0 : 0 < q ^ 11 := by positivity
    have hq11_1 : q ^ 11 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
    simpa [Real.norm_of_nonneg (pow_nonneg hq11_0.le _)] using summable_θ₃ hq11_0 hq11_1
  have hm := (summable_mul_of_summable_norm h1 h2)
  refine hm.congr fun p => ?_
  rw [← pow_mul, ← pow_add]

private lemma summable_prod_s_odd {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Summable (fun p : ℤ × ℤ => s ^ (p.1.natAbs ^ 2 + 11 * p.2.natAbs ^ 2)) :=
  summable_prod_norm_q hs0 hs1

private lemma int_pent_nonneg (n : ℤ) : 0 ≤ n * (3 * n - 1) := by
  have h : n ≤ -1 ∨ n = 0 ∨ 1 ≤ n := by omega
  rcases h with h | rfl | h <;> nlinarith

private lemma summable_pentagonal_norm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℤ => ‖(-1 : ℝ) ^ n * q ^ (n * (3 * n - 1)).toNat‖) := by
  refine (summable_pow_natAbs hq0.le hq1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  have h1 : ‖(-1 : ℝ) ^ n‖ = 1 := by
    rw [norm_zpow, Real.norm_eq_abs, abs_neg, abs_one, one_zpow]
  rw [norm_mul, h1, one_mul, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
  refine pow_le_pow_of_le_one hq0.le hq1.le ?_
  have hnn : 0 ≤ n * (3 * n - 1) := int_pent_nonneg n
  have hge : (n.natAbs : ℤ) ≤ n * (3 * n - 1) := by
    have hc : n ≤ -1 ∨ n = 0 ∨ 1 ≤ n := by omega
    rcases hc with h | rfl | h
    · have : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
      rw [this]; nlinarith
    · simp
    · have : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
      rw [this]; nlinarith
  omega

private def chi (X : ℤ) : ℝ := if X % 12 = 1 ∨ X % 12 = 11 then 1 else -1

private lemma chi_neg (X : ℤ) : chi (-X) = chi X := by
  unfold chi
  by_cases h : X % 12 = 1 ∨ X % 12 = 11
  · have h' : (-X) % 12 = 1 ∨ (-X) % 12 = 11 := by omega
    rw [if_pos h, if_pos h']
  · have h' : ¬((-X) % 12 = 1 ∨ (-X) % 12 = 11) := by omega
    rw [if_neg h, if_neg h']

private lemma chi_six_mul_sub_one (j : ℤ) : chi (6 * j - 1) = (-1 : ℝ) ^ j := by
  unfold chi
  rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (6 * (k + k) - 1) % 12 = 11 := by omega
    rw [if_pos (Or.inr hmod)]
    rw [← two_mul, zpow_mul]; norm_num
  · have hmod : ¬((6 * (2 * k + 1) - 1) % 12 = 1 ∨ (6 * (2 * k + 1) - 1) % 12 = 11) := by omega
    rw [if_neg hmod]
    rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num

private lemma chi_mul_of_diff_mod_12 {X Y : ℤ} (hX2 : X % 2 = 1) (hX3 : X % 3 ≠ 0) :
    ((Y - X) % 12 = 0 → chi X * chi Y = 1) ∧
    ((Y - X) % 12 = 6 → chi X * chi Y = -1) := by
  constructor
  · intro h
    have hmod : Y % 12 = X % 12 := by omega
    unfold chi; rw [hmod]
    split_ifs <;> norm_num
  · intro h
    unfold chi
    have hcases : X % 12 = 1 ∨ X % 12 = 5 ∨ X % 12 = 7 ∨ X % 12 = 11 := by omega
    rcases hcases with h1 | h5 | h7 | h11
    · have hY : Y % 12 = 7 := by omega
      simp [h1, hY]
    · have hY : Y % 12 = 11 := by omega
      simp [h5, hY]
    · have hY : Y % 12 = 1 := by omega
      simp [h7, hY]
    · have hY : Y % 12 = 5 := by omega
      simp [h11, hY]

private def S1_div3 : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 6 = 3}
private def S1_ndiv3 : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 2 = 1 ∧ (p.1 + p.2) % 3 ≠ 0}
private def S2_div3 : Set (ℤ × ℤ) := {p | p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ (p.1 + p.2) % 12 = 6}
private def S2_ndiv3 : Set (ℤ × ℤ) :=
  {p | p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ (p.1 + p.2) % 4 = 2 ∧ (p.1 + p.2) % 3 ≠ 0}
private def G6 : Set ℤ := {X | X % 2 = 1 ∧ X % 3 ≠ 0}
private def G6_pair : Set (ℤ × ℤ) := {p | p.1 ∈ G6 ∧ p.2 ∈ G6}
private def T1 : Set (ℤ × ℤ) := {p | p.1 % 2 = 1 ∧ p.1 % 3 ≠ 0 ∧ (p.2 - p.1) % 12 = 0}
private def T2 : Set (ℤ × ℤ) := {p | p.1 % 2 = 1 ∧ p.1 % 3 ≠ 0 ∧ (p.2 - p.1) % 12 = 6}

private lemma schroter_step1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    θ₃ q * θ₃ (q ^ 11) - θ₄ q * θ₄ (q ^ 11) =
      2 * ((∑' p : S1_div3, q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2)) +
        (∑' p : S1_ndiv3, q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2))) := by
  have hq11_0 : 0 < q ^ 11 := by positivity
  have hq11_1 : q ^ 11 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hsum_q : Summable (fun p : ℤ × ℤ => q ^ (p.1.natAbs ^ 2 + 11 * p.2.natAbs ^ 2)) :=
    summable_prod_norm_q hq0 hq1
  have hθ3_prod : θ₃ q * θ₃ (q ^ 11) =
      ∑' p : ℤ × ℤ, q ^ (p.1.natAbs ^ 2 + 11 * p.2.natAbs ^ 2) := by
    rw [θ₃, θ₃, tsum_mul_tsum_of_summable_norm
      (by simpa [Real.norm_of_nonneg (pow_nonneg hq0.le _)] using summable_θ₃ hq0 hq1)
      (by simpa [Real.norm_of_nonneg (pow_nonneg hq11_0.le _)] using summable_θ₃ hq11_0 hq11_1)]
    congr 1; ext p; rw [← pow_mul q 11, ← pow_add]
  have hθ4_prod : θ₄ q * θ₄ (q ^ 11) =
      ∑' p : ℤ × ℤ, (-1 : ℝ) ^ (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + 11 * p.2.natAbs ^ 2) := by
    rw [θ₄, θ₄, tsum_mul_tsum_of_summable_norm (summable_θ₄_norm hq0 hq1)
      (summable_θ₄_norm hq11_0 hq11_1)]
    congr 1; ext p
    rw [← pow_mul q 11, zpow_add₀ (by norm_num), pow_add]; ring
  let S1 : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 2 = 1}
  have hθ3_sub_θ4 : θ₃ q * θ₃ (q ^ 11) - θ₄ q * θ₄ (q ^ 11) =
      2 * ∑' p : S1, q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) := by
    have hsum_θ4p : Summable (fun p : ℤ × ℤ =>
        (-1 : ℝ) ^ (p.1 + p.2) * q ^ (p.1.natAbs ^ 2 + 11 * p.2.natAbs ^ 2)) := by
      refine hsum_q.of_norm_bounded fun p => ?_
      have h1 : ‖(-1 : ℝ) ^ (p.1 + p.2)‖ = 1 := by
        rw [norm_zpow, Real.norm_eq_abs, abs_neg, abs_one, one_zpow]
      rw [norm_mul, h1, one_mul, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
    rw [hθ3_prod, hθ4_prod, ← hsum_q.tsum_subtype_add_tsum_subtype_compl S1,
      ← hsum_θ4p.tsum_subtype_add_tsum_subtype_compl S1]
    have hS1_neg : (∑' p : S1, (-1 : ℝ) ^ (p.1.1 + p.1.2) * q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2)) =
        -(∑' p : S1, q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2)) := by
      rw [← tsum_neg]; congr 1; ext ⟨p, hp⟩
      have hodd : Odd (p.1 + p.2) := Int.odd_iff.mpr hp
      rcases hodd with ⟨k, hk⟩
      rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num
    have hS1c_eq : (∑' p : (S1ᶜ : Set (ℤ × ℤ)),
          (-1 : ℝ) ^ (p.1.1 + p.1.2) * q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2)) =
        ∑' p : (S1ᶜ : Set (ℤ × ℤ)), q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) := by
      congr 1; ext ⟨p, hp⟩
      simp only [S1, Set.mem_compl_iff, Set.mem_ofPred_eq] at hp
      have hev : Even (p.1 + p.2) := Int.even_iff.mpr (by omega)
      rcases hev with ⟨k, hk⟩
      rw [hk, ← two_mul, zpow_mul]; norm_num
    rw [hS1_neg, hS1c_eq]; ring
  rw [hθ3_sub_θ4]
  congr 1
  let D : Set S1 := {p | (p.1.1 + p.1.2) % 3 = 0}
  have hsp : (∑' p : D, q ^ (p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2)) +
      (∑' p : (Dᶜ : Set S1), q ^ (p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2)) =
      ∑' p : S1, q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) :=
    (hsum_q.subtype (· ∈ S1)).tsum_subtype_add_tsum_subtype_compl D
  rw [← hsp]
  congr 1
  · let e : D ≃ S1_div3 :=
      { toFun := fun p => ⟨p.1.1, by
          have h1 := p.1.2; have h2 := p.2
          simp only [S1, D, S1_div3, Set.mem_ofPred_eq] at h1 h2 ⊢; omega⟩
        invFun := fun p => ⟨⟨p.1, by
          have h1 := p.2; simp only [S1, S1_div3, Set.mem_ofPred_eq] at h1 ⊢; omega⟩, by
          have h1 := p.2; simp only [D, S1_div3, Set.mem_ofPred_eq] at h1 ⊢; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.tsum_eq (fun p => q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2))
  · let e : (Dᶜ : Set S1) ≃ S1_ndiv3 :=
      { toFun := fun p => ⟨p.1.1, by
          have h1 := p.1.2; have h2 := p.2
          simp only [S1, D, S1_ndiv3, Set.mem_compl_iff, Set.mem_ofPred_eq] at h1 h2 ⊢
          exact ⟨h1, h2⟩⟩
        invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.tsum_eq (fun p => q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2))

private lemma schroter_step2 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    θ₂_of s * θ₂_of (s ^ 11) =
      2 * ((∑' p : S2_div3, s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2)) +
        (∑' p : S2_ndiv3, s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2))) := by
  have hs11_0 : 0 < s ^ 11 := by positivity
  have hs11_1 : s ^ 11 < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
  have hsum_s : Summable (fun p : ℤ × ℤ => s ^ (p.1.natAbs ^ 2 + 11 * p.2.natAbs ^ 2)) :=
    summable_prod_s_odd hs0 hs1
  let Odd2 : Set (ℤ × ℤ) := {p | p.1 % 2 = 1 ∧ p.2 % 2 = 1}
  let S2 : Set (ℤ × ℤ) := {p | p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ (p.1 + p.2) % 4 = 2}
  have hθ2_prod : θ₂_of s * θ₂_of (s ^ 11) =
      2 * ∑' p : S2, s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) := by
    have h0 : θ₂_of s * θ₂_of (s ^ 11) =
        ∑' p : Odd2, s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) := by
      rw [θ₂_of, θ₂_of, tsum_mul_tsum_of_summable_norm
        (by simpa [Real.norm_of_nonneg (pow_nonneg hs0.le _)] using summable_θ₂_of hs0 hs1)
        (by simpa [Real.norm_of_nonneg (pow_nonneg hs11_0.le _)] using summable_θ₂_of hs11_0 hs11_1)]
      let e : (ℤ × ℤ) ≃ Odd2 :=
        { toFun := fun p => ⟨(2 * p.1 + 1, 2 * p.2 + 1), by simp [Odd2]⟩
          invFun := fun p => ((p.1.1 - 1) / 2, (p.1.2 - 1) / 2)
          left_inv := fun p => by ext <;> dsimp <;> omega
          right_inv := fun ⟨⟨u, v⟩, hu, hv⟩ => by ext <;> dsimp <;> omega }
      rw [← e.tsum_eq (fun p => s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2))]
      congr 1; ext p
      simp only [e, Equiv.coe_fn_mk, ← pow_mul, ← pow_add]
    rw [h0]
    let C : Set Odd2 := {p | (p.1.1 + p.1.2) % 4 = 2}
    have hsp : (∑' p : C, s ^ (p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2)) +
        (∑' p : (Cᶜ : Set Odd2), s ^ (p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2)) =
        ∑' p : Odd2, s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) :=
      (hsum_s.subtype (· ∈ Odd2)).tsum_subtype_add_tsum_subtype_compl C
    rw [← hsp]
    have hflip : (∑' p : (Cᶜ : Set Odd2), s ^ (p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2)) =
        ∑' p : C, s ^ (p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2) := by
      let ef : (Cᶜ : Set Odd2) ≃ C :=
        { toFun := fun p => ⟨⟨(p.1.1.1, -p.1.1.2), by
            have h1 := p.1.2; simp only [Odd2, Set.mem_ofPred_eq] at h1 ⊢; omega⟩, by
            have h1 := p.1.2; have h2 := p.2
            simp only [Odd2, C, Set.mem_compl_iff, Set.mem_ofPred_eq] at h1 h2 ⊢; omega⟩
          invFun := fun p => ⟨⟨(p.1.1.1, -p.1.1.2), by
            have h1 := p.1.2; simp only [Odd2, Set.mem_ofPred_eq] at h1 ⊢; omega⟩, by
            have h1 := p.1.2; have h2 := p.2
            simp only [Odd2, C, Set.mem_compl_iff, Set.mem_ofPred_eq] at h1 h2 ⊢; omega⟩
          left_inv := fun ⟨⟨⟨u, v⟩, _⟩, _⟩ => by ext <;> simp
          right_inv := fun ⟨⟨⟨u, v⟩, _⟩, _⟩ => by ext <;> simp }
      rw [← ef.tsum_eq (fun p => s ^ (p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2))]
      congr 1; ext p
      simp [ef, Int.natAbs_neg]
    rw [hflip, ← two_mul]
    congr 1
    let eC : C ≃ S2 :=
      { toFun := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
        invFun := fun p => ⟨⟨p.1, p.2.1, p.2.2.1⟩, p.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact eC.tsum_eq (fun p => s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2))
  rw [hθ2_prod]
  congr 1
  let D : Set S2 := {p | (p.1.1 + p.1.2) % 3 = 0}
  have hsp : (∑' p : D, s ^ (p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2)) +
      (∑' p : (Dᶜ : Set S2), s ^ (p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2)) =
      ∑' p : S2, s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) :=
    (hsum_s.subtype (· ∈ S2)).tsum_subtype_add_tsum_subtype_compl D
  rw [← hsp]
  congr 1
  · let e : D ≃ S2_div3 :=
      { toFun := fun p => ⟨p.1.1, by
          have h1 := p.1.2; have h2 := p.2
          simp only [S2, D, S2_div3, Set.mem_ofPred_eq] at h1 h2 ⊢; omega⟩
        invFun := fun p => ⟨⟨p.1, by
          have h1 := p.2; simp only [S2, S2_div3, Set.mem_ofPred_eq] at h1 ⊢; omega⟩, by
          have h1 := p.2; simp only [D, S2_div3, Set.mem_ofPred_eq] at h1 ⊢; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.tsum_eq (fun p => s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2))
  · let e : (Dᶜ : Set S2) ≃ S2_ndiv3 :=
      { toFun := fun p => ⟨p.1.1, by
          have h1 := p.1.2; have h2 := p.2
          simp only [S2, D, S2_ndiv3, Set.mem_compl_iff, Set.mem_ofPred_eq] at h1 h2 ⊢
          exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩⟩
        invFun := fun p => ⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩, p.2.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.tsum_eq (fun p => s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2))

private lemma schroter_bij3 (s : ℝ) :
    (∑' p : S1_div3, (s ^ 4) ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2)) =
      ∑' p : S2_div3, s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) := by
  let e3 : S1_div3 ≃ S2_div3 :=
    { toFun := fun p => ⟨((-5 * p.1.1 - 11 * p.1.2) / 3, (-p.1.1 + 5 * p.1.2) / 3), by
        have h := p.2; simp only [S1_div3, S2_div3, Set.mem_ofPred_eq] at h ⊢; omega⟩
      invFun := fun p => ⟨((-5 * p.1.1 - 11 * p.1.2) / 12, (-p.1.1 + 5 * p.1.2) / 12), by
        have h := p.2; simp only [S1_div3, S2_div3, Set.mem_ofPred_eq] at h ⊢; omega⟩
      left_inv := fun ⟨⟨m, n⟩, h⟩ => by
        simp only [S1_div3, Set.mem_ofPred_eq] at h
        ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨u, v⟩, h⟩ => by
        simp only [S2_div3, Set.mem_ofPred_eq] at h
        ext <;> dsimp <;> omega }
  rw [← e3.tsum_eq (fun p => s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2))]
  congr 1; ext ⟨⟨m, n⟩, h⟩
  simp only [S1_div3, Set.mem_ofPred_eq] at h
  dsimp only [e3, Equiv.coe_fn_mk]
  rw [← pow_mul]
  congr 1
  set u := (-5 * m - 11 * n) / 3
  set v := (-m + 5 * n) / 3
  have hu : 3 * u = -5 * m - 11 * n := by omega
  have hv : 3 * v = -m + 5 * n := by omega
  have hq9 : (9 : ℤ) * (u ^ 2 + 11 * v ^ 2) = 9 * (4 * (m ^ 2 + 11 * n ^ 2)) := by
    calc (9 : ℤ) * (u ^ 2 + 11 * v ^ 2)
        = (3 * u) ^ 2 + 11 * (3 * v) ^ 2 := by ring
      _ = (-5 * m - 11 * n) ^ 2 + 11 * (-m + 5 * n) ^ 2 := by rw [hu, hv]
      _ = 9 * (4 * (m ^ 2 + 11 * n ^ 2)) := by ring
  have hq_int : (u ^ 2 + 11 * v ^ 2 : ℤ) = 4 * (m ^ 2 + 11 * n ^ 2) := by linarith
  have hcast : ((4 * (m.natAbs ^ 2 + 11 * n.natAbs ^ 2) : ℕ) : ℤ) =
      ((u.natAbs ^ 2 + 11 * v.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast; simp only [sq_abs]; linarith
  exact Int.ofNat.inj hcast

private lemma summable_G6_chi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun p : G6_pair =>
      chi p.1.1 * chi p.1.2 * q ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12)) := by
  have hsum_G6 : Summable (fun p : G6_pair =>
      q ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12)) := by
    have h_r0 : 0 < q ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hq0 _
    have h_r1 : q ^ (1 / 12 : ℝ) < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
    have h_dom := (summable_prod_norm_q h_r0 h_r1).subtype G6_pair
    refine h_dom.of_nonneg_of_le (fun _ => by positivity) (fun ⟨⟨X, Y⟩, hX, hY⟩ => ?_)
    have hdiv12 : 12 ∣ (X.natAbs ^ 2 + 11 * Y.natAbs ^ 2) := by
      have hX6 : X % 6 = 1 ∨ X % 6 = 5 := by simp [G6] at hX; omega
      have hY6 : Y % 6 = 1 ∨ Y % 6 = 5 := by simp [G6] at hY; omega
      have hXsq : X ^ 2 % 12 = 1 := by
        rcases hX6 with h | h
        · obtain ⟨k, rfl⟩ : ∃ k, X = 6 * k + 1 := ⟨X / 6, by omega⟩
          have : (6 * k + 1) ^ 2 = 12 * (3 * k ^ 2 + k) + 1 := by ring
          omega
        · obtain ⟨k, rfl⟩ : ∃ k, X = 6 * k + 5 := ⟨X / 6, by omega⟩
          have : (6 * k + 5) ^ 2 = 12 * (3 * k ^ 2 + 5 * k + 2) + 1 := by ring
          omega
      have hYsq : Y ^ 2 % 12 = 1 := by
        rcases hY6 with h | h
        · obtain ⟨k, rfl⟩ : ∃ k, Y = 6 * k + 1 := ⟨Y / 6, by omega⟩
          have : (6 * k + 1) ^ 2 = 12 * (3 * k ^ 2 + k) + 1 := by ring
          omega
        · obtain ⟨k, rfl⟩ : ∃ k, Y = 6 * k + 5 := ⟨Y / 6, by omega⟩
          have : (6 * k + 5) ^ 2 = 12 * (3 * k ^ 2 + 5 * k + 2) + 1 := by ring
          omega
      have hcast : ((X.natAbs ^ 2 + 11 * Y.natAbs ^ 2 : ℕ) : ℤ) = X ^ 2 + 11 * Y ^ 2 := by
        push_cast; simp only [sq_abs]
      omega
    rcases hdiv12 with ⟨d, hd⟩
    dsimp only [Function.comp_def]
    rw [hd, Nat.mul_div_cancel_left d (by norm_num)]
    have heq : (q ^ (1 / 12 : ℝ)) ^ (12 * d) = q ^ d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      have : (1 / 12 : ℝ) * ((12 * d : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    exact le_of_eq heq.symm
  refine hsum_G6.of_norm_bounded fun p => ?_
  have hc1 : ‖chi p.1.1‖ = 1 := by unfold chi; split_ifs <;> norm_num
  have hc2 : ‖chi p.1.2‖ = 1 := by unfold chi; split_ifs <;> norm_num
  rw [norm_mul, norm_mul, hc1, hc2, one_mul, one_mul, Real.norm_of_nonneg (pow_nonneg hq0.le _)]

private lemma schroter_rhs_G6 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    4 * q * Eprod (q ^ 2) * Eprod ((q ^ 11) ^ 2) =
      ∑' p : G6_pair,
        chi p.1.1 * chi p.1.2 * q ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12) := by
  have hq11_0 : 0 < q ^ 11 := by positivity
  have hq11_1 : q ^ 11 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  rw [euler_pentagonal hq0 hq1, euler_pentagonal hq11_0 hq11_1]
  rw [mul_assoc (4 * q), tsum_mul_tsum_of_summable_norm
    (summable_pentagonal_norm hq0 hq1) (summable_pentagonal_norm hq11_0 hq11_1)]
  let eG6 : (ℤ × Bool) ≃ G6 :=
    { toFun := fun jb =>
        ⟨if jb.2 then 1 - 6 * jb.1 else 6 * jb.1 - 1, by
          cases jb.2 <;> (simp [G6]; try omega)⟩
      invFun := fun X =>
        if X.1 % 6 = 1 then ((1 - X.1) / 6, true) else ((X.1 + 1) / 6, false)
      left_inv := fun ⟨j, b⟩ => by
        cases b
        · have h5 : (6 * j - 1) % 6 ≠ 1 := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, h5]
          ext <;> dsimp <;> omega
        · have h1 : (1 - 6 * j) % 6 = 1 := by omega
          simp only [↓reduceIte, h1]
          ext <;> dsimp <;> omega
      right_inv := fun ⟨X, hX⟩ => by
        simp only [G6, Set.mem_ofPred_eq] at hX
        have hX6 : X % 6 = 1 ∨ X % 6 = 5 := by
          have h6 : X % 6 = 0 ∨ X % 6 = 1 ∨ X % 6 = 2 ∨ X % 6 = 3 ∨ X % 6 = 4 ∨ X % 6 = 5 := by omega
          rcases h6 with h | h | h | h | h | h <;> omega
        rcases hX6 with h1 | h5
        · simp only [h1, ↓reduceIte]; ext; dsimp; omega
        · have h1 : X % 6 ≠ 1 := by omega
          simp only [h1, ↓reduceIte, Bool.false_eq_true]; ext; dsimp; omega }
  let ePair : ((ℤ × ℤ) × (Bool × Bool)) ≃ G6_pair :=
    { toFun := fun x => ⟨((eG6 (x.1.1, x.2.1)).1, (eG6 (x.1.2, x.2.2)).1),
        (eG6 (x.1.1, x.2.1)).2, (eG6 (x.1.2, x.2.2)).2⟩
      invFun := fun p =>
        (((eG6.symm ⟨p.1.1, p.2.1⟩).1, (eG6.symm ⟨p.1.2, p.2.2⟩).1),
         ((eG6.symm ⟨p.1.1, p.2.1⟩).2, (eG6.symm ⟨p.1.2, p.2.2⟩).2))
      left_inv := fun ⟨⟨j, k⟩, ⟨b1, b2⟩⟩ => by
        have h1 := eG6.left_inv (j, b1)
        have h2 := eG6.left_inv (k, b2)
        ext <;> simp [h1, h2]
      right_inv := fun ⟨⟨X, Y⟩, hX, hY⟩ => by
        have h1 := congr_arg Subtype.val (eG6.right_inv ⟨X, hX⟩)
        have h2 := congr_arg Subtype.val (eG6.right_inv ⟨Y, hY⟩)
        ext <;> simp [h1, h2] }
  rw [← ePair.tsum_eq]
  have hsum_pull : Summable (fun x : (ℤ × ℤ) × (Bool × Bool) =>
      chi (ePair x).1.1 * chi (ePair x).1.2 *
        q ^ (((ePair x).1.1.natAbs ^ 2 + 11 * (ePair x).1.2.natAbs ^ 2) / 12)) :=
    ePair.summable_iff.mpr (summable_G6_chi hq0 hq1)
  rw [hsum_pull.tsum_prod' (fun p => hsum_pull.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
  have hinner : ∀ p : ℤ × ℤ,
      (∑' b : Bool × Bool,
        chi (ePair (p, b)).1.1 * chi (ePair (p, b)).1.2 *
          q ^ (((ePair (p, b)).1.1.natAbs ^ 2 + 11 * (ePair (p, b)).1.2.natAbs ^ 2) / 12)) =
      4 * q * (((-1 : ℝ) ^ p.1 * q ^ (p.1 * (3 * p.1 - 1)).toNat) *
        ((-1 : ℝ) ^ p.2 * (q ^ 11) ^ (p.2 * (3 * p.2 - 1)).toNat)) := by
    intro ⟨j, k⟩
    rw [tsum_fintype]
    have hterm : ∀ b1 b2 : Bool,
        chi (ePair ((j, k), (b1, b2))).1.1 * chi (ePair ((j, k), (b1, b2))).1.2 *
          q ^ (((ePair ((j, k), (b1, b2))).1.1.natAbs ^ 2 +
            11 * (ePair ((j, k), (b1, b2))).1.2.natAbs ^ 2) / 12) =
        q * (((-1 : ℝ) ^ j * q ^ (j * (3 * j - 1)).toNat) *
          ((-1 : ℝ) ^ k * (q ^ 11) ^ (k * (3 * k - 1)).toNat)) := by
      intro b1 b2
      have hc1 : chi (eG6 (j, b1)).1 = (-1 : ℝ) ^ j := by
        cases b1
        · exact chi_six_mul_sub_one j
        · change chi (1 - 6 * j) = (-1 : ℝ) ^ j
          rw [show (1 - 6 * j : ℤ) = -(6 * j - 1) by ring, chi_neg]
          exact chi_six_mul_sub_one j
      have hc2 : chi (eG6 (k, b2)).1 = (-1 : ℝ) ^ k := by
        cases b2
        · exact chi_six_mul_sub_one k
        · change chi (1 - 6 * k) = (-1 : ℝ) ^ k
          rw [show (1 - 6 * k : ℤ) = -(6 * k - 1) by ring, chi_neg]
          exact chi_six_mul_sub_one k
      have ha1 : (eG6 (j, b1)).1.natAbs = (6 * j - 1).natAbs := by
        cases b1
        · rfl
        · change (1 - 6 * j : ℤ).natAbs = (6 * j - 1).natAbs
          rw [show (1 - 6 * j : ℤ) = -(6 * j - 1) by ring, Int.natAbs_neg]
      have ha2 : (eG6 (k, b2)).1.natAbs = (6 * k - 1).natAbs := by
        cases b2
        · rfl
        · change (1 - 6 * k : ℤ).natAbs = (6 * k - 1).natAbs
          rw [show (1 - 6 * k : ℤ) = -(6 * k - 1) by ring, Int.natAbs_neg]
      have hexp : ((6 * j - 1).natAbs ^ 2 + 11 * (6 * k - 1).natAbs ^ 2) / 12 =
          1 + (j * (3 * j - 1)).toNat + 11 * (k * (3 * k - 1)).toNat := by
        have hjnn : 0 ≤ j * (3 * j - 1) := int_pent_nonneg j
        have hknn : 0 ≤ k * (3 * k - 1) := int_pent_nonneg k
        have h12 : ((6 * j - 1).natAbs ^ 2 + 11 * (6 * k - 1).natAbs ^ 2 : ℕ) =
            12 * (1 + (j * (3 * j - 1)).toNat + 11 * (k * (3 * k - 1)).toNat) := by
          rw [← Int.natCast_inj]
          push_cast
          simp only [sq_abs, Int.toNat_of_nonneg hjnn, Int.toNat_of_nonneg hknn]
          ring
        rw [h12, Nat.mul_div_cancel_left _ (by norm_num)]
      change chi (eG6 (j, b1)).1 * chi (eG6 (k, b2)).1 *
        q ^ (((eG6 (j, b1)).1.natAbs ^ 2 + 11 * (eG6 (k, b2)).1.natAbs ^ 2) / 12) = _
      rw [hc1, hc2, ha1, ha2, hexp, pow_add, pow_add, pow_one, ← pow_mul]
      ring
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hterm]
    ring
  simp_rw [hinner, tsum_mul_left]

private lemma mod12_eq_six_of_mod2_mod3 {X Y : ℤ}
    (hX2 : X % 2 = 1) (hY2 : Y % 2 = 1) (h3 : X % 3 = Y % 3) (h12 : (Y - X) % 12 ≠ 0) :
    (Y - X) % 12 = 6 := by
  have h2 : (Y - X) % 2 = 0 := by omega
  have h3' : (Y - X) % 3 = 0 := by omega
  have h6 : (Y - X) % 6 = 0 := by
    have hc : (Y - X) % 6 = 0 ∨ (Y - X) % 6 = 1 ∨ (Y - X) % 6 = 2 ∨
              (Y - X) % 6 = 3 ∨ (Y - X) % 6 = 4 ∨ (Y - X) % 6 = 5 := by omega
    rcases hc with h | h | h | h | h | h <;> omega
  have hc2 : (Y - X) / 6 % 2 = 0 ∨ (Y - X) / 6 % 2 = 1 := by omega
  rcases hc2 with h | h <;> omega

private lemma schroter_G6_to_T {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' p : G6_pair,
      chi p.1.1 * chi p.1.2 * q ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12)) =
    2 * (∑' p : T1, q ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12)) -
    2 * (∑' p : T2, q ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12)) := by
  have hsum_G6_chi := summable_G6_chi hq0 hq1
  let Eq3 : Set G6_pair := {p | p.1.1 % 3 = p.1.2 % 3}
  rw [← hsum_G6_chi.tsum_subtype_add_tsum_subtype_compl Eq3]
  have hflip3 : (∑' p : (Eq3ᶜ : Set G6_pair),
        chi p.1.1.1 * chi p.1.1.2 * q ^ ((p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2) / 12)) =
      ∑' p : Eq3,
        chi p.1.1.1 * chi p.1.1.2 * q ^ ((p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2) / 12) := by
    let ef : (Eq3ᶜ : Set G6_pair) ≃ Eq3 :=
      { toFun := fun p => ⟨⟨(p.1.1.1, -p.1.1.2), by
          have h := p.1.2; simp only [G6_pair, G6, Set.mem_ofPred_eq] at h ⊢; omega⟩, by
          have h1 := p.1.2
          have h2 : p.1.1.1 % 3 ≠ p.1.1.2 % 3 := p.2
          simp only [G6_pair, G6, Set.mem_ofPred_eq] at h1
          show p.1.1.1 % 3 = (-p.1.1.2) % 3
          have hx3 : p.1.1.1 % 3 = 1 ∨ p.1.1.1 % 3 = 2 := by omega
          have hy3 : p.1.1.2 % 3 = 1 ∨ p.1.1.2 % 3 = 2 := by omega
          rcases hx3 with hx3 | hx3 <;> rcases hy3 with hy3 | hy3 <;> omega⟩
        invFun := fun p => ⟨⟨(p.1.1.1, -p.1.1.2), by
          have h := p.1.2; simp only [G6_pair, G6, Set.mem_ofPred_eq] at h ⊢; omega⟩, by
          have h1 := p.1.2
          have h2 : p.1.1.1 % 3 = p.1.1.2 % 3 := p.2
          simp only [G6_pair, G6, Set.mem_ofPred_eq] at h1
          show p.1.1.1 % 3 ≠ (-p.1.1.2) % 3
          have hx3 : p.1.1.1 % 3 = 1 ∨ p.1.1.1 % 3 = 2 := by omega
          have hy3 : p.1.1.2 % 3 = 1 ∨ p.1.1.2 % 3 = 2 := by omega
          rcases hx3 with hx3 | hx3 <;> rcases hy3 with hy3 | hy3 <;> omega⟩
        left_inv := fun ⟨⟨⟨X, Y⟩, _⟩, _⟩ => by ext <;> simp
        right_inv := fun ⟨⟨⟨X, Y⟩, _⟩, _⟩ => by ext <;> simp }
    rw [← ef.tsum_eq]
    congr 1; ext p
    simp [ef, chi_neg, Int.natAbs_neg]
  rw [hflip3, ← two_mul]
  let D0 : Set Eq3 := {p | (p.1.1.2 - p.1.1.1) % 12 = 0}
  have hsp : (∑' p : D0,
        chi p.1.1.1.1 * chi p.1.1.1.2 *
          q ^ ((p.1.1.1.1.natAbs ^ 2 + 11 * p.1.1.1.2.natAbs ^ 2) / 12)) +
      (∑' p : (D0ᶜ : Set Eq3),
        chi p.1.1.1.1 * chi p.1.1.1.2 *
          q ^ ((p.1.1.1.1.natAbs ^ 2 + 11 * p.1.1.1.2.natAbs ^ 2) / 12)) =
      ∑' p : Eq3,
        chi p.1.1.1 * chi p.1.1.2 *
          q ^ ((p.1.1.1.natAbs ^ 2 + 11 * p.1.1.2.natAbs ^ 2) / 12) :=
    (hsum_G6_chi.subtype (· ∈ Eq3)).tsum_subtype_add_tsum_subtype_compl D0
  rw [← hsp]
  have hD0 : (∑' p : D0,
        chi p.1.1.1.1 * chi p.1.1.1.2 *
          q ^ ((p.1.1.1.1.natAbs ^ 2 + 11 * p.1.1.1.2.natAbs ^ 2) / 12)) =
      ∑' p : T1, q ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12) := by
    let e : D0 ≃ T1 :=
      { toFun := fun p => ⟨p.1.1.1, p.1.1.2.1.1, p.1.1.2.1.2, p.2⟩
        invFun := fun p => ⟨⟨⟨p.1, by
          have h := p.2; simp only [T1, G6_pair, G6, Set.mem_ofPred_eq] at h ⊢; omega⟩, by
          have h := p.2; simp only [T1, Eq3, Set.mem_ofPred_eq] at h ⊢; omega⟩, p.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.tsum_eq]
    congr 1; ext p
    have hc := (chi_mul_of_diff_mod_12 p.1.1.2.1.1 p.1.1.2.1.2).1 p.2
    simp only [e, Equiv.coe_fn_mk, hc, one_mul]
  have hD6 : (∑' p : (D0ᶜ : Set Eq3),
        chi p.1.1.1.1 * chi p.1.1.1.2 *
          q ^ ((p.1.1.1.1.natAbs ^ 2 + 11 * p.1.1.1.2.natAbs ^ 2) / 12)) =
      -(∑' p : T2, q ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12)) := by
    let e : (D0ᶜ : Set Eq3) ≃ T2 :=
      { toFun := fun p => ⟨p.1.1.1,
          p.1.1.2.1.1, p.1.1.2.1.2,
          mod12_eq_six_of_mod2_mod3 p.1.1.2.1.1 p.1.1.2.2.1 p.1.2 p.2⟩
        invFun := fun p => ⟨⟨⟨p.1, by
          have h := p.2; simp only [T2, G6_pair, G6, Set.mem_ofPred_eq] at h ⊢; omega⟩, by
          have h := p.2; simp only [T2, Eq3, Set.mem_ofPred_eq] at h ⊢; omega⟩, by
          have h := p.2; simp only [T2, D0, Set.mem_compl_iff, Set.mem_ofPred_eq] at h ⊢; omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← tsum_neg, ← e.tsum_eq]
    congr 1; ext p
    have h6 : (p.1.1.1.2 - p.1.1.1.1) % 12 = 6 :=
      mod12_eq_six_of_mod2_mod3 p.1.1.2.1.1 p.1.1.2.2.1 p.1.2 p.2
    have hc := (chi_mul_of_diff_mod_12 p.1.1.2.1.1 p.1.1.2.1.2).2 h6
    simp only [e, Equiv.coe_fn_mk, hc, neg_one_mul]
  rw [hD0, hD6]; ring

private lemma schroter_bij1 (q : ℝ) :
    (∑' p : S1_ndiv3, q ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2)) =
      ∑' p : T1, q ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12) := by
  let e1 : S1_ndiv3 ≃ T1 :=
    { toFun := fun p => ⟨(p.1.1 - 11 * p.1.2, p.1.1 + p.1.2), by
        have h := p.2; simp only [S1_ndiv3, T1, Set.mem_ofPred_eq] at h ⊢; omega⟩
      invFun := fun p => ⟨(p.1.2 - (p.1.2 - p.1.1) / 12, (p.1.2 - p.1.1) / 12), by
        have h := p.2; simp only [S1_ndiv3, T1, Set.mem_ofPred_eq] at h ⊢; omega⟩
      left_inv := fun ⟨⟨m, n⟩, h⟩ => by
        simp only [S1_ndiv3, Set.mem_ofPred_eq] at h
        ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨X, Y⟩, h⟩ => by
        simp only [T1, Set.mem_ofPred_eq] at h
        ext <;> dsimp <;> omega }
  rw [← e1.tsum_eq]
  congr 1; ext ⟨⟨m, n⟩, _⟩
  dsimp only [e1, Equiv.coe_fn_mk]
  congr 1
  have h12 : ((m - 11 * n).natAbs ^ 2 + 11 * (m + n).natAbs ^ 2 : ℕ) =
      12 * (m.natAbs ^ 2 + 11 * n.natAbs ^ 2) := by
    rw [← Int.natCast_inj]
    push_cast
    simp only [sq_abs]
    ring
  rw [h12, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma schroter_bij2 (s : ℝ) :
    (∑' p : S2_ndiv3, s ^ (p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2)) =
      ∑' p : T2, (s ^ 4) ^ ((p.1.1.natAbs ^ 2 + 11 * p.1.2.natAbs ^ 2) / 12) := by
  let e2 : S2_ndiv3 ≃ T2 :=
    { toFun := fun p => ⟨((p.1.1 - 11 * p.1.2) / 2, (p.1.1 + p.1.2) / 2), by
        have h := p.2; simp only [S2_ndiv3, T2, Set.mem_ofPred_eq] at h ⊢; omega⟩
      invFun := fun p => ⟨(2 * p.1.2 - (p.1.2 - p.1.1) / 6, (p.1.2 - p.1.1) / 6), by
        have h := p.2; simp only [S2_ndiv3, T2, Set.mem_ofPred_eq] at h ⊢; omega⟩
      left_inv := fun ⟨⟨u, v⟩, h⟩ => by
        simp only [S2_ndiv3, Set.mem_ofPred_eq] at h
        ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨X, Y⟩, h⟩ => by
        simp only [T2, Set.mem_ofPred_eq] at h
        ext <;> dsimp <;> omega }
  rw [← e2.tsum_eq]
  congr 1; ext ⟨⟨u, v⟩, h⟩
  simp only [S2_ndiv3, Set.mem_ofPred_eq] at h
  dsimp only [e2, Equiv.coe_fn_mk]
  rw [← pow_mul]
  congr 1
  set X := (u - 11 * v) / 2
  set Y := (u + v) / 2
  have hX : 2 * X = u - 11 * v := by omega
  have hY : 2 * Y = u + v := by omega
  have hq4 : (4 : ℤ) * (X ^ 2 + 11 * Y ^ 2) = 4 * (3 * (u ^ 2 + 11 * v ^ 2)) := by
    calc (4 : ℤ) * (X ^ 2 + 11 * Y ^ 2)
        = (2 * X) ^ 2 + 11 * (2 * Y) ^ 2 := by ring
      _ = (u - 11 * v) ^ 2 + 11 * (u + v) ^ 2 := by rw [hX, hY]
      _ = 4 * (3 * (u ^ 2 + 11 * v ^ 2)) := by ring
  have hquad : (X ^ 2 + 11 * Y ^ 2 : ℤ) = 3 * (u ^ 2 + 11 * v ^ 2) := by linarith
  have h4 : 4 ∣ (u.natAbs ^ 2 + 11 * v.natAbs ^ 2) := by
    have hu2 : u ^ 2 % 4 = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
      have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      omega
    have hv2 : v ^ 2 % 4 = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 1 := ⟨v / 2, by omega⟩
      have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
      omega
    have hc : ((u.natAbs ^ 2 + 11 * v.natAbs ^ 2 : ℕ) : ℤ) = u ^ 2 + 11 * v ^ 2 := by
      push_cast; simp only [sq_abs]
    omega
  have hnat : X.natAbs ^ 2 + 11 * Y.natAbs ^ 2 = 3 * (u.natAbs ^ 2 + 11 * v.natAbs ^ 2) := by
    rw [← Int.natCast_inj]
    push_cast; simp only [sq_abs]
    exact hquad
  rcases h4 with ⟨d, hd⟩
  rw [hnat, hd]
  have h12 : 3 * (4 * d) = 12 * d := by ring
  rw [h12, Nat.mul_div_cancel_left d (by norm_num)]

private theorem schroter_11 {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    θ₃ (s ^ 4) * θ₃ ((s ^ 4) ^ 11) - θ₄ (s ^ 4) * θ₄ ((s ^ 4) ^ 11) -
      θ₂_of s * θ₂_of (s ^ 11) =
    4 * (s ^ 4) * Eprod ((s ^ 4) ^ 2) * Eprod (((s ^ 4) ^ 11) ^ 2) := by
  have hq0 : 0 < s ^ 4 := by positivity
  have hq1 : s ^ 4 < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
  rw [schroter_step1 hq0 hq1, schroter_step2 hs0 hs1, schroter_bij3 s,
    schroter_rhs_G6 hq0 hq1, schroter_G6_to_T hq0 hq1, ← schroter_bij1 (s ^ 4),
    ← schroter_bij2 s]
  ring

private lemma algebra_finish {A1 B1 D1 x t : ℝ}
    (hB1 : 0 < B1) (hD1 : 0 < D1) (hx : 0 < x)
    (hA1_gt : 0 < A1 ^ 2 - 2 * B1 * D1)
    (hcube : (A1 ^ 2 - 2 * B1 * D1) ^ 3 = 16 * A1 ^ 2 * B1 ^ 2 * D1 ^ 2)
    (hx_sq : A1 ^ 2 = 2 * x ^ 2 * B1 * D1)
    (ht : t ^ 3 - t ^ 2 - t - 1 = 0) : t = x := by
  have hBD : 0 < B1 * D1 := mul_pos hB1 hD1
  have hx_gt1 : 1 < x := by
    have h1 : 0 < (2 * x ^ 2 - 2) * (B1 * D1) := by
      have : A1 ^ 2 - 2 * B1 * D1 = (2 * x ^ 2 - 2) * (B1 * D1) := by rw [hx_sq]; ring
      linarith
    have h2 : 0 < 2 * x ^ 2 - 2 := pos_of_mul_pos_left h1 hBD.le
    nlinarith
  have hx_eq6 : (x ^ 2 - 1) ^ 3 = 4 * x ^ 2 := by
    have hBD3 : (B1 * D1) ^ 3 ≠ 0 := (pow_pos hBD 3).ne'
    apply mul_right_cancel₀ hBD3
    have h1 : (A1 ^ 2 - 2 * B1 * D1) ^ 3 = 8 * ((x ^ 2 - 1) ^ 3 * (B1 * D1) ^ 3) := by
      rw [hx_sq]; ring
    have h2 : 16 * A1 ^ 2 * B1 ^ 2 * D1 ^ 2 = 8 * (4 * x ^ 2 * (B1 * D1) ^ 3) := by
      rw [hx_sq]; ring
    linarith
  have hx_cubic : x ^ 3 - x ^ 2 - x - 1 = 0 := by
    have hfac : (x ^ 3 - x ^ 2 - x - 1) * (x ^ 3 + x ^ 2 - x + 1) = 0 := by
      linear_combination hx_eq6
    have hpos : 0 < x ^ 3 + x ^ 2 - x + 1 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact h0
    · linarith
  have ht_gt1 : 1 < t := by
    by_contra hle
    push Not at hle
    rcases le_or_gt t 0 with ht0 | ht0
    · have : t ^ 3 - t ^ 2 - t - 1 < 0 := by nlinarith [sq_nonneg (t + 1 / 2), sq_nonneg t]
      linarith
    · have : t ^ 3 - t ^ 2 - t - 1 < 0 := by nlinarith [sq_nonneg t]
      linarith
  have htx : (t - x) * (t ^ 2 + t * x + x ^ 2 - t - x - 1) = 0 := by
    linear_combination ht - hx_cubic
  have hquad_pos : 0 < t ^ 2 + t * x + x ^ 2 - t - x - 1 := by nlinarith
  rcases mul_eq_zero.mp htx with h0 | h0
  · linarith
  · linarith

end Helpers

/-! ### Part 5: Algebraic Finish -/

theorem OMA.solution : type_of% @OMA.S_oeis_a058265.main := by
  intro t ht
  set r11 := Real.sqrt 11
  have hr11_pos : 0 < r11 := Real.sqrt_pos.mpr (by norm_num)
  have hr11_sq : r11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  set s := Real.exp (-Real.pi / (4 * r11))
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (by positivity)
  set q := s ^ 4
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
  have hq11_0 : 0 < q ^ 11 := by positivity
  have hq11_1 : q ^ 11 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq_exp : q = Real.exp (-(Real.pi / r11)) := by
    dsimp only [q, s]
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; field_simp
  have hq11_exp : q ^ 11 = Real.exp (-(Real.pi * r11)) := by
    rw [hq_exp, ← Real.exp_nat_mul]
    congr 1; push_cast
    have : 11 / r11 = r11 := by rw [div_eq_iff hr11_pos.ne']; linarith [hr11_sq]
    calc (11 : ℝ) * -(Real.pi / r11) = -(Real.pi * (11 / r11)) := by ring
      _ = -(Real.pi * r11) := by rw [this]
  have hs11_exp : s ^ 11 = Real.exp (-Real.pi * r11 / 4) := by
    dsimp only [s]
    rw [← Real.exp_nat_mul]
    congr 1; push_cast
    have : 11 / r11 = r11 := by rw [div_eq_iff hr11_pos.ne']; linarith [hr11_sq]
    calc (11 : ℝ) * (-Real.pi / (4 * r11)) = -Real.pi * (11 / r11) / 4 := by ring
      _ = -Real.pi * r11 / 4 := by rw [this]
  -- Modular transformations at τ = i / √11
  set c := Real.sqrt r11
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hr11_pos
  have h_inv_t : (Real.sqrt (1 / r11))⁻¹ = c := by
    rw [one_div, Real.sqrt_inv, inv_inv]
  have hmod3 : θ₃ q = c * θ₃ (q ^ 11) := by
    have hp := θ₃_poisson (by positivity : 0 < 1 / r11)
    rw [h_inv_t] at hp
    have h1 : -Real.pi * (1 / r11) = -(Real.pi / r11) := by ring
    have h2 : -Real.pi / (1 / r11) = -(Real.pi * r11) := by field_simp
    rw [h1, h2, ← hq_exp, ← hq11_exp] at hp
    exact hp
  have hmod4 : θ₄ q = c * θ₂_of (s ^ 11) := by
    have hp := θ₄_poisson (by positivity : 0 < 1 / r11)
    rw [h_inv_t] at hp
    have h1 : -Real.pi * (1 / r11) = -(Real.pi / r11) := by ring
    have h2 : -Real.pi / (4 * (1 / r11)) = -Real.pi * r11 / 4 := by field_simp
    rw [h1, h2, ← hq_exp, ← hs11_exp] at hp
    exact hp
  have hmod2 : θ₂_of s = c * θ₄ (q ^ 11) := by
    have hp := θ₂_poisson (by positivity : 0 < 1 / r11)
    rw [h_inv_t] at hp
    have h1 : -Real.pi * (1 / r11) / 4 = -Real.pi / (4 * r11) := by ring
    have h2 : -Real.pi / (1 / r11) = -(Real.pi * r11) := by field_simp
    rw [h1, h2, ← hq11_exp] at hp
    exact hp
  -- Combine Schröter + Jacobi triple product cube identity
  set a := θ₃ q
  set b := θ₄ q
  set d := θ₂_of s
  set A1 := θ₃ (q ^ 11)
  set B1 := θ₄ (q ^ 11)
  set D1 := θ₂_of (s ^ 11)
  have hB1_pos : 0 < B1 := θ₄_pos hq11_0 hq11_1
  have hD1_pos : 0 < D1 := θ₂_of_pos (by positivity) (pow_lt_one₀ hs0.le hs1 (by norm_num))
  have hsch := schroter_11 hs0 hs1
  have hE1_pos : 0 < Eprod (q ^ 2) := Eprod_pos (by positivity) (pow_lt_one₀ hq0.le hq1 (by norm_num))
  have hE11_pos : 0 < Eprod ((q ^ 11) ^ 2) :=
    Eprod_pos (by positivity) (pow_lt_one₀ hq11_0.le hq11_1 (by norm_num))
  have hdiff_pos : 0 < a * A1 - b * B1 - d * D1 := by
    rw [hsch]; positivity
  have hjac1 : d * a * b = 2 * s * Eprod (q ^ 2) ^ 3 := by
    have h := θ₂_mul_θ₃_mul_θ₄ hs0 hs1
    have h8 : s ^ 8 = q ^ 2 := by dsimp only [q]; ring
    rw [h8] at h; exact h
  have hjac11 : D1 * A1 * B1 = 2 * s ^ 11 * Eprod ((q ^ 11) ^ 2) ^ 3 := by
    have hs11_0 : 0 < s ^ 11 := by positivity
    have hs11_1 : s ^ 11 < 1 := pow_lt_one₀ hs0.le hs1 (by norm_num)
    have h := θ₂_mul_θ₃_mul_θ₄ hs11_0 hs11_1
    have h4 : (s ^ 11) ^ 4 = q ^ 11 := by dsimp only [q]; ring
    have h8 : (s ^ 11) ^ 8 = (q ^ 11) ^ 2 := by dsimp only [q]; ring
    rw [h4, h8] at h; exact h
  have hcube : (a * A1 - b * B1 - d * D1) ^ 3 = 16 * a * b * d * A1 * B1 * D1 := by
    rw [hsch]
    have hq3 : q ^ 3 = s * s ^ 11 := by dsimp only [q]; ring
    calc (4 * q * Eprod (q ^ 2) * Eprod ((q ^ 11) ^ 2)) ^ 3
        = 16 * (2 * s * Eprod (q ^ 2) ^ 3) * (2 * s ^ 11 * Eprod ((q ^ 11) ^ 2) ^ 3) := by
          linear_combination 64 * Eprod (q ^ 2) ^ 3 * Eprod ((q ^ 11) ^ 2) ^ 3 * hq3
      _ = 16 * (d * a * b) * (D1 * A1 * B1) := by rw [← hjac1, ← hjac11]
      _ = 16 * a * b * d * A1 * B1 * D1 := by ring
  -- Substitute modular transformations a = c*A1, b = c*D1, d = c*B1
  have hdiff_sub : 0 < c * (A1 ^ 2 - 2 * B1 * D1) := by
    have : a * A1 - b * B1 - d * D1 = c * (A1 ^ 2 - 2 * B1 * D1) := by
      rw [hmod3, hmod4, hmod2]; ring
    linarith
  have hA1_gt : 0 < A1 ^ 2 - 2 * B1 * D1 := pos_of_mul_pos_right hdiff_sub hc_pos.le
  have hcube_sub : (A1 ^ 2 - 2 * B1 * D1) ^ 3 = 16 * A1 ^ 2 * B1 ^ 2 * D1 ^ 2 := by
    rw [hmod3, hmod4, hmod2] at hcube
    have hc3 : c ^ 3 ≠ 0 := (pow_pos hc_pos 3).ne'
    apply mul_left_cancel₀ hc3
    calc c ^ 3 * (A1 ^ 2 - 2 * B1 * D1) ^ 3
        = (c * A1 * A1 - c * D1 * B1 - c * B1 * D1) ^ 3 := by ring
      _ = 16 * (c * A1) * (c * D1) * (c * B1) * A1 * B1 * D1 := hcube
      _ = c ^ 3 * (16 * A1 ^ 2 * B1 ^ 2 * D1 ^ 2) := by ring
  -- Relate to x = A(q^11) * A(q) / √2
  set x := A (q ^ 11) * A q / Real.sqrt 2
  have hx_pos : 0 < x := div_pos (mul_pos (A_pos hq11_0 hq11_1) (A_pos hq0 hq1)) (by positivity)
  have hx_sq : A1 ^ 2 = 2 * x ^ 2 * B1 * D1 := by
    have h2 : 2 * x ^ 2 = A (q ^ 11) ^ 2 * A q ^ 2 := by
      dsimp only [x]
      rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow]
      ring
    rw [A_sq_eq hq11_0 hq11_1, A_sq_eq hq0 hq1] at h2
    have hab : a / b = A1 / D1 := by
      rw [hmod3, hmod4]
      exact mul_div_mul_left A1 D1 hc_pos.ne'
    have h2' : 2 * x ^ 2 = A1 ^ 2 / (B1 * D1) := by
      rw [h2, hab, div_mul_div_comm, sq]
    rw [eq_div_iff (mul_pos hB1_pos hD1_pos).ne'] at h2'
    linarith
  rw [← hq11_exp, ← hq_exp]
  exact algebra_finish hB1_pos hD1_pos hx_pos hA1_gt hcube_sub hx_sq ht
