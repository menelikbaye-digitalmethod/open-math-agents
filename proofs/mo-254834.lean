import OMAStatements.S_mo_254834

open MeasureTheory

noncomputable section

private def aSeq (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (8 ^ (k + 1))

private def bSeq (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (8 ^ k + 1)

private lemma aSeq_pos (k : ℕ) : 0 < aSeq k := by
  dsimp [aSeq]; positivity

private lemma bSeq_pos (k : ℕ) : 0 < bSeq k := by
  dsimp [bSeq]; positivity

private lemma bSeq_succ_eq (k : ℕ) : bSeq (k + 1) = aSeq k / 2 := by
  dsimp [aSeq, bSeq]
  rw [pow_succ, div_eq_mul_inv]
  ring

private lemma bSeq_succ_lt_aSeq (k : ℕ) : bSeq (k + 1) < aSeq k := by
  rw [bSeq_succ_eq]
  linarith [aSeq_pos k]

private lemma two_mul_aSeq_lt_half_bSeq (k : ℕ) : 2 * aSeq k < bSeq k / 2 := by
  dsimp [aSeq, bSeq]
  have h2 : 2 * (1 / 2 : ℝ) ^ (8 ^ k + 3) = (1 / 2 : ℝ) ^ (8 ^ k + 2) := by
    rw [pow_succ]; ring
  have hb : (1 / 2 : ℝ) ^ (8 ^ k + 1) / 2 = (1 / 2 : ℝ) ^ (8 ^ k + 2) := by
    rw [pow_succ]; ring
  have hlt3 : 8 ^ k + 3 < 8 ^ (k + 1) := by
    have h1 : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega
  have hlt_pow : (1 / 2 : ℝ) ^ (8 ^ (k + 1)) < (1 / 2 : ℝ) ^ (8 ^ k + 3) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt3
  calc
    2 * (1 / 2 : ℝ) ^ (8 ^ (k + 1)) < 2 * (1 / 2 : ℝ) ^ (8 ^ k + 3) := by gcongr
    _ = (1 / 2 : ℝ) ^ (8 ^ k + 2) := h2
    _ = (1 / 2 : ℝ) ^ (8 ^ k + 1) / 2 := hb.symm

private lemma aSeq_lt_bSeq (k : ℕ) : aSeq k < bSeq k := by
  linarith [aSeq_pos k, two_mul_aSeq_lt_half_bSeq k, bSeq_pos k]

private lemma bSeq_le_quarter (k : ℕ) : bSeq k ≤ 1 / 4 := by
  dsimp [bSeq]
  have h2 : 2 ≤ 8 ^ k + 1 := by
    have : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by norm_num)
    omega
  calc
    (1 / 2 : ℝ) ^ (8 ^ k + 1) ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
    _ = 1 / 4 := by norm_num

private lemma aSeq_antitone : Antitone aSeq := by
  apply antitone_nat_of_succ_le
  intro k
  dsimp [aSeq]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma bSeq_antitone : Antitone bSeq := by
  apply antitone_nat_of_succ_le
  intro k
  exact (bSeq_succ_lt_aSeq k).le.trans (aSeq_lt_bSeq k).le

private def bump (k : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - aSeq k) / aSeq k) *
    Real.smoothTransition ((bSeq k - r) / (bSeq k / 2))

private lemma bump_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bump k) := by
  unfold bump
  refine (Real.smoothTransition.contDiff.comp ?_).mul
    (Real.smoothTransition.contDiff.comp ?_)
  · exact ((contDiff_id.sub contDiff_const).div_const _)
  · exact ((contDiff_const.sub contDiff_id).div_const _)

private lemma bump_nonneg (k : ℕ) (r : ℝ) : 0 ≤ bump k r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump_le_one (k : ℕ) (r : ℝ) : bump k r ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

private lemma bump_eq_zero_of_le_a (k : ℕ) {r : ℝ} (hr : r ≤ aSeq k) : bump k r = 0 := by
  dsimp [bump]
  have h : (r - aSeq k) / aSeq k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (aSeq_pos k).le
  rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]

private lemma bump_eq_zero_of_b_le (k : ℕ) {r : ℝ} (hr : bSeq k ≤ r) : bump k r = 0 := by
  dsimp [bump]
  have hb : 0 < bSeq k / 2 := by linarith [bSeq_pos k]
  have h : (bSeq k - r) / (bSeq k / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
  rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]

private lemma bump_eq_one_of_mem (k : ℕ) {r : ℝ} (h1 : 2 * aSeq k ≤ r) (h2 : r ≤ bSeq k / 2) :
    bump k r = 1 := by
  dsimp [bump]
  have ha : 1 ≤ (r - aSeq k) / aSeq k := by
    rw [le_div_iff₀ (aSeq_pos k)]
    linarith
  have hb : 1 ≤ (bSeq k - r) / (bSeq k / 2) := by
    have hb2 : 0 < bSeq k / 2 := by linarith [bSeq_pos k]
    rw [le_div_iff₀ hb2]
    linarith
  rw [Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb, mul_one]

private def eta (r : ℝ) : ℝ := ∑' k : ℕ, aSeq k * bump k r

private lemma eta_eq_single {r : ℝ} {k : ℕ} (hk : bSeq (k + 1) < r)
    (hupper : ∀ j < k, r ≤ aSeq j) :
    eta r = aSeq k * bump k r := by
  dsimp [eta]
  apply tsum_eq_single k
  intro j hj
  rcases lt_or_gt_of_ne hj with hjk | hkj
  · rw [bump_eq_zero_of_le_a j (hupper j hjk), mul_zero]
  · have hjb : bSeq j ≤ bSeq (k + 1) := bSeq_antitone (by omega)
    rw [bump_eq_zero_of_b_le j (hjb.trans hk.le), mul_zero]

private lemma eta_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) : eta r = 0 := by
  dsimp [eta]
  have h0 : (fun k : ℕ => aSeq k * bump k r) = fun _ => 0 := funext fun j => by
    rw [bump_eq_zero_of_le_a j (hr.trans (aSeq_pos j).le), mul_zero]
  rw [h0, tsum_zero]

private lemma bSeq_tendsto_zero : Filter.Tendsto bSeq Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsub : Filter.Tendsto (fun k : ℕ => 8 ^ k + 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun k hk => ?_⟩
    have h1 : k ≤ 8 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
    omega
  exact hpow.comp hsub

private lemma eta_pos_rep {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, bSeq (k + 1) < r ∧ (∀ j < k, r ≤ aSeq j) ∧ eta r = aSeq k * bump k r := by
  classical
  have hex : ∃ k : ℕ, bSeq (k + 1) < r := by
    obtain ⟨N, hN⟩ := (bSeq_tendsto_zero.eventually (gt_mem_nhds hr)).exists
    exact ⟨N, (bSeq_antitone (Nat.le_succ N)).trans_lt hN⟩
  let k := Nat.find hex
  have hk : bSeq (k + 1) < r := Nat.find_spec hex
  have hupper : ∀ j < k, r ≤ aSeq j := by
    intro j hj
    by_cases hk0 : k = 0
    · omega
    · have hprev : r ≤ bSeq k := by
        have hk1 : k - 1 + 1 = k := by omega
        have hnot := Nat.find_min hex (show k - 1 < k by omega)
        push Not at hnot
        rwa [hk1] at hnot
      have ha_lt : r < aSeq (k - 1) := hprev.trans_lt (by
        have := bSeq_succ_lt_aSeq (k - 1)
        rwa [show k - 1 + 1 = k by omega] at this)
      exact ha_lt.le.trans (aSeq_antitone (by omega))
  exact ⟨k, hk, hupper, eta_eq_single hk hupper⟩

private lemma eta_contDiffAt_pos {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ (⊤ : ℕ∞) eta r := by
  classical
  have hex : ∃ k : ℕ, bSeq (k + 1) < r := by
    obtain ⟨N, hN⟩ := (bSeq_tendsto_zero.eventually (gt_mem_nhds hr)).exists
    exact ⟨N, (bSeq_antitone (Nat.le_succ N)).trans_lt hN⟩
  let k := Nat.find hex
  have hk : bSeq (k + 1) < r := Nat.find_spec hex
  by_cases hk0 : k = 0
  · have hk' : bSeq 1 < r := by rw [hk0] at hk; exact hk
    refine ((bump_contDiff 0).const_smul (aSeq 0)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hk'] with x hx
    rw [smul_eq_mul]
    exact eta_eq_single hx (fun j hj => by omega)
  · have hprev : r ≤ bSeq k := by
      have hk1 : k - 1 + 1 = k := by omega
      have hnot := Nat.find_min hex (show k - 1 < k by omega)
      push Not at hnot
      rwa [hk1] at hnot
    have ha_lt : r < aSeq (k - 1) := hprev.trans_lt (by
      have := bSeq_succ_lt_aSeq (k - 1)
      rwa [show k - 1 + 1 = k by omega] at this)
    have hmem : r ∈ Set.Ioo (bSeq (k + 1)) (aSeq (k - 1)) := ⟨hk, ha_lt⟩
    refine ((bump_contDiff k).const_smul (aSeq k)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
    rw [smul_eq_mul]
    exact eta_eq_single hx.1 (fun j hj => hx.2.le.trans (aSeq_antitone (by omega)))

private lemma eta_nonneg (r : ℝ) : 0 ≤ eta r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [eta_eq_zero_of_nonpos hr]
  · obtain ⟨k, _, _, hrep⟩ := eta_pos_rep hr
    rw [hrep]
    exact mul_nonneg (aSeq_pos k).le (bump_nonneg k r)

private lemma eta_le_self {r : ℝ} (hr : 0 ≤ r) : eta r ≤ r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [eta_eq_zero_of_nonpos le_rfl]
  · obtain ⟨k, _, _, hrep⟩ := eta_pos_rep hpos
    rw [hrep]
    rcases le_or_gt r (aSeq k) with hra | hra
    · rw [bump_eq_zero_of_le_a k hra, mul_zero]
      exact hr
    · calc
        aSeq k * bump k r ≤ aSeq k * 1 := mul_le_mul_of_nonneg_left (bump_le_one k r) (aSeq_pos k).le
        _ = aSeq k := mul_one _
        _ ≤ r := hra.le

private lemma eta_eq_aSeq {k : ℕ} {r : ℝ} (h1 : 2 * aSeq k ≤ r) (h2 : r ≤ bSeq k / 2) :
    eta r = aSeq k := by
  have hk : bSeq (k + 1) < r := by
    rw [bSeq_succ_eq]
    linarith [aSeq_pos k]
  have hupper : ∀ j < k, r ≤ aSeq j := by
    intro j hj
    have hjb : bSeq k ≤ bSeq (j + 1) := bSeq_antitone (by omega)
    have hja : bSeq (j + 1) < aSeq j := bSeq_succ_lt_aSeq j
    linarith [bSeq_pos k]
  rw [eta_eq_single hk hupper, bump_eq_one_of_mem k h1 h2, mul_one]

private lemma eta_le_aSeq {k : ℕ} {r : ℝ} (hr : r ≤ bSeq k) : eta r ≤ aSeq k := by
  rcases le_or_gt r 0 with h0 | h0
  · rw [eta_eq_zero_of_nonpos h0]
    exact (aSeq_pos k).le
  · obtain ⟨j, hj, _, hrep⟩ := eta_pos_rep h0
    have hkj : k ≤ j := by
      by_contra hlt
      have hjk : j + 1 ≤ k := by omega
      have hle : bSeq k ≤ bSeq (j + 1) := bSeq_antitone hjk
      linarith
    rw [hrep]
    calc
      aSeq j * bump j r ≤ aSeq j * 1 := mul_le_mul_of_nonneg_left (bump_le_one j r) (aSeq_pos j).le
      _ = aSeq j := mul_one _
      _ ≤ aSeq k := aSeq_antitone hkj

private def phi (p : ℝ × ℝ) : ℝ := eta |p.1 - p.2|

private lemma phi_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) phi {p : ℝ × ℝ | p.1 ≠ p.2} := by
  intro p hp
  have hne : p.1 ≠ p.2 := hp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < p.2 - p.1 := sub_pos.mpr hlt
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => eta (q.2 - q.1)) p :=
      (eta_contDiffAt_pos hpos).comp p (contDiffAt_snd.sub contDiffAt_fst)
    refine (hcd.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hopen : IsOpen {q : ℝ × ℝ | q.1 < q.2} := isOpen_lt continuous_fst continuous_snd
    filter_upwards [hopen.mem_nhds hlt] with q hq
    dsimp [phi]
    rw [abs_of_neg (sub_neg.mpr hq), neg_sub]
  · have hpos : 0 < p.1 - p.2 := sub_pos.mpr hgt
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => eta (q.1 - q.2)) p :=
      (eta_contDiffAt_pos hpos).comp p (contDiffAt_fst.sub contDiffAt_snd)
    refine (hcd.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hopen : IsOpen {q : ℝ × ℝ | q.2 < q.1} := isOpen_lt continuous_snd continuous_fst
    filter_upwards [hopen.mem_nhds hgt] with q hq
    dsimp [phi]
    rw [abs_of_pos (sub_pos.mpr hq)]

private lemma phi_diag (t : ℝ) : phi (t, t) = 0 := by
  dsimp [phi]
  rw [sub_self, abs_zero, eta_eq_zero_of_nonpos le_rfl]

private lemma phi_bounds (t s : ℝ) : 0 ≤ phi (t, s) ∧ phi (t, s) ≤ |t - s| :=
  ⟨eta_nonneg _, eta_le_self (abs_nonneg _)⟩

private lemma eta_measurable : Measurable eta := by
  have hcont : ContinuousOn eta (Set.Ioi 0) :=
    fun r hr => (eta_contDiffAt_pos hr).continuousAt.continuousWithinAt
  have hpiece : Set.piecewise (Set.Ioi (0 : ℝ)) eta (fun _ => 0) = eta := by
    ext r
    by_cases hr : r ∈ Set.Ioi (0 : ℝ)
    · simp [Set.piecewise, hr]
    · simp only [Set.piecewise, hr, ↓reduceIte]
      have hr0 : r ≤ 0 := not_lt.mp hr
      exact (eta_eq_zero_of_nonpos hr0).symm
  rw [← hpiece]
  exact hcont.measurable_piecewise continuousOn_const measurableSet_Ioi

private lemma phi_measurable : Measurable phi :=
  eta_measurable.comp (measurable_fst.sub measurable_snd).abs

private def lamSeq (k : ℕ) : ℝ := (Real.pi / 2) / aSeq k

private lemma lamSeq_pos (k : ℕ) : 0 < lamSeq k := by
  dsimp [lamSeq]
  exact div_pos (half_pos Real.pi_pos) (aSeq_pos k)

private lemma lamSeq_mul_aSeq (k : ℕ) : lamSeq k * aSeq k = Real.pi / 2 := by
  dsimp [lamSeq]
  exact div_mul_cancel₀ _ (aSeq_pos k).ne'

private lemma abs_sin_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : |Real.sin x| ≤ x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hpos : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (hx1.trans (by linarith [Real.two_le_pi]))
    rw [abs_of_nonneg hpos]
    exact Real.sin_le hx
  · exact (Real.abs_sin_le_one x).trans hx1.le

private def kernel (lam t s : ℝ) : ℝ := Real.sin (lam * phi (t, s)) / |t - s|

private lemma kernel_abs_le {lam : ℝ} (hlam : 0 ≤ lam) (t s : ℝ) : |kernel lam t s| ≤ lam := by
  dsimp [kernel]
  by_cases hts : t = s
  · subst hts
    simp [hlam]
  · have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts)
    have hphi := phi_bounds t s
    have harg : 0 ≤ lam * phi (t, s) := mul_nonneg hlam hphi.1
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc
      |Real.sin (lam * phi (t, s))| ≤ lam * phi (t, s) := abs_sin_le_of_nonneg harg
      _ ≤ lam * |t - s| := mul_le_mul_of_nonneg_left hphi.2 hlam

private lemma kernel_measurable (lam : ℝ) : Measurable (fun p : ℝ × ℝ => kernel lam p.1 p.2) :=
  (Real.measurable_sin.comp (measurable_const.mul phi_measurable)).div
    (measurable_fst.sub measurable_snd).abs

private def lowFun (k : ℕ) (t s : ℝ) : ℝ :=
  if s ∈ Set.Icc (t + 2 * aSeq k) (t + bSeq k / 2) then (s - t)⁻¹
  else if s ∈ Set.Icc 0 (t - bSeq k) then -((t - s)⁻¹)
  else if s ∈ Set.Icc (t + bSeq k) 1 then -((s - t)⁻¹)
  else 0

private lemma lowFun_le_kernel (k : ℕ) {t s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    lowFun k t s ≤ kernel (lamSeq k) t s := by
  have ha_pos := aSeq_pos k
  have hb_pos := bSeq_pos k
  have h2ab := two_mul_aSeq_lt_half_bSeq k
  dsimp [lowFun, kernel]
  by_cases h2 : s ∈ Set.Icc (t + 2 * aSeq k) (t + bSeq k / 2)
  · rw [if_pos h2]
    have hst_pos : 0 < s - t := by linarith [h2.1]
    have heta : eta |t - s| = aSeq k := by
      rw [abs_of_neg (sub_neg.mpr (by linarith [h2.1])), neg_sub]
      exact eta_eq_aSeq (by linarith [h2.1]) (by linarith [h2.2])
    have harg : lamSeq k * phi (t, s) = Real.pi / 2 := by
      dsimp [phi]
      rw [heta, lamSeq_mul_aSeq]
    rw [harg, Real.sin_pi_div_two, abs_of_neg (sub_neg.mpr (by linarith [h2.1])), neg_sub, one_div]
  · rw [if_neg h2]
    by_cases h1 : s ∈ Set.Icc 0 (t - bSeq k)
    · rw [if_pos h1]
      have hts_pos : 0 < t - s := by linarith [h1.2]
      rw [abs_of_pos hts_pos, div_eq_mul_inv, ← neg_one_mul]
      exact mul_le_mul_of_nonneg_right (Real.neg_one_le_sin _) (inv_nonneg.mpr hts_pos.le)
    · rw [if_neg h1]
      by_cases h3 : s ∈ Set.Icc (t + bSeq k) 1
      · rw [if_pos h3]
        have hst_pos : 0 < s - t := by linarith [h3.1]
        rw [abs_of_neg (sub_neg.mpr (by linarith [h3.1])), neg_sub, div_eq_mul_inv, ← neg_one_mul]
        exact mul_le_mul_of_nonneg_right (Real.neg_one_le_sin _) (inv_nonneg.mpr hst_pos.le)
      · rw [if_neg h3]
        have hs_low : t - bSeq k < s := by
          by_contra hle
          push Not at hle
          exact h1 ⟨hs.1, hle⟩
        have hs_high : s < t + bSeq k := by
          by_contra hge
          push Not at hge
          exact h3 ⟨hge, hs.2⟩
        have habs : |t - s| ≤ bSeq k := abs_le.mpr ⟨by linarith, by linarith⟩
        have hphi : phi (t, s) ≤ aSeq k := eta_le_aSeq habs
        have harg_nonneg : 0 ≤ lamSeq k * phi (t, s) :=
          mul_nonneg (lamSeq_pos k).le (phi_bounds t s).1
        have harg_le : lamSeq k * phi (t, s) ≤ Real.pi / 2 := by
          calc
            lamSeq k * phi (t, s) ≤ lamSeq k * aSeq k :=
              mul_le_mul_of_nonneg_left hphi (lamSeq_pos k).le
            _ = Real.pi / 2 := lamSeq_mul_aSeq k
        have hsin : 0 ≤ Real.sin (lamSeq k * phi (t, s)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi harg_nonneg (harg_le.trans (by linarith [Real.pi_pos]))
        exact div_nonneg hsin (abs_nonneg _)

private lemma lowFun_eq_indicators (k : ℕ) (t : ℝ) :
    lowFun k t =
      Set.indicator (Set.Icc (t + 2 * aSeq k) (t + bSeq k / 2)) (fun s => (s - t)⁻¹) -
        Set.indicator (Set.Icc 0 (t - bSeq k)) (fun s => (t - s)⁻¹) -
        Set.indicator (Set.Icc (t + bSeq k) 1) (fun s => (s - t)⁻¹) := by
  have ha_pos := aSeq_pos k
  have hb_pos := bSeq_pos k
  have h2ab := two_mul_aSeq_lt_half_bSeq k
  ext s
  dsimp [lowFun]
  by_cases h2 : s ∈ Set.Icc (t + 2 * aSeq k) (t + bSeq k / 2)
  · have h1 : s ∉ Set.Icc 0 (t - bSeq k) := fun h => by linarith [h.2, h2.1]
    have h3 : s ∉ Set.Icc (t + bSeq k) 1 := fun h => by linarith [h.1, h2.2]
    simp [Set.indicator, h2, h1, h3]
  · by_cases h1 : s ∈ Set.Icc 0 (t - bSeq k)
    · have h3 : s ∉ Set.Icc (t + bSeq k) 1 := fun h => by linarith [h.1, h1.2]
      simp [Set.indicator, h2, h1, h3]
    · by_cases h3 : s ∈ Set.Icc (t + bSeq k) 1
      · simp [Set.indicator, h2, h1, h3]
      · simp [Set.indicator, h2, h1, h3]

private lemma integrableOn_inv_sub_left {a b t : ℝ} (ht : t < a) :
    IntegrableOn (fun s => (s - t)⁻¹) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun s => (s - t)⁻¹) (Set.Icc a b) := by
    intro s hs
    exact (continuousAt_id.sub continuousAt_const).inv₀
      (fun h => by change s - t = 0 at h; linarith [hs.1]) |>.continuousWithinAt
  exact hcont.integrableOn_Icc

private lemma integrableOn_inv_sub_right {a b t : ℝ} (ht : b < t) :
    IntegrableOn (fun s => (t - s)⁻¹) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun s => (t - s)⁻¹) (Set.Icc a b) := by
    intro s hs
    exact (continuousAt_const.sub continuousAt_id).inv₀
      (fun h => by change t - s = 0 at h; linarith [hs.2]) |>.continuousWithinAt
  exact hcont.integrableOn_Icc

private lemma log_div_bSeq_le (k : ℕ) {x : ℝ} (hx0 : bSeq k ≤ x) (hx1 : x ≤ 1) :
    Real.log (x / bSeq k) ≤ ((8 : ℝ) ^ k + 1) * Real.log 2 := by
  have hb_pos := bSeq_pos k
  have hdiv : x / bSeq k ≤ 1 / bSeq k := div_le_div_of_nonneg_right hx1 hb_pos.le
  have h1b : 1 / bSeq k = (2 : ℝ) ^ (8 ^ k + 1) := by
    dsimp [bSeq]
    rw [one_div, one_div, inv_pow, inv_inv]
  calc
    Real.log (x / bSeq k) ≤ Real.log (1 / bSeq k) :=
      Real.log_le_log (div_pos (lt_of_lt_of_le hb_pos hx0) hb_pos) hdiv
    _ = Real.log ((2 : ℝ) ^ (8 ^ k + 1)) := by rw [h1b]
    _ = ((8 ^ k + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (8 ^ k + 1)
    _ = ((8 : ℝ) ^ k + 1) * Real.log 2 := by push_cast; rfl

private lemma integral_lowFun_lower (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (5 * (8 : ℝ) ^ k - 5) * Real.log 2 ≤ ∫ s in Set.Icc (0 : ℝ) 1, lowFun k t s := by
  have ha_pos := aSeq_pos k
  have hb_pos := bSeq_pos k
  have h2ab := two_mul_aSeq_lt_half_bSeq k
  have hb_le := bSeq_le_quarter k
  have ht1_le : 0 ≤ t - bSeq k := by linarith [ht.1]
  have ht3_le : t + bSeq k ≤ 1 := by linarith [ht.2]
  have hI2_sub : Set.Icc (t + 2 * aSeq k) (t + bSeq k / 2) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have hI1_sub : Set.Icc 0 (t - bSeq k) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun s hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hI3_sub : Set.Icc (t + bSeq k) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.1, ht.1], hs.2⟩
  have hint2 : IntegrableOn (Set.indicator (Set.Icc (t + 2 * aSeq k) (t + bSeq k / 2))
      (fun s => (s - t)⁻¹)) (Set.Icc (0 : ℝ) 1) :=
    ((integrableOn_inv_sub_left (by linarith)).integrable_indicator
      measurableSet_Icc).integrableOn
  have hint1 : IntegrableOn (Set.indicator (Set.Icc 0 (t - bSeq k))
      (fun s => (t - s)⁻¹)) (Set.Icc (0 : ℝ) 1) :=
    ((integrableOn_inv_sub_right (by linarith)).integrable_indicator
      measurableSet_Icc).integrableOn
  have hint3 : IntegrableOn (Set.indicator (Set.Icc (t + bSeq k) 1)
      (fun s => (s - t)⁻¹)) (Set.Icc (0 : ℝ) 1) :=
    ((integrableOn_inv_sub_left (by linarith)).integrable_indicator
      measurableSet_Icc).integrableOn
  have hint21 : IntegrableOn (fun s =>
      Set.indicator (Set.Icc (t + 2 * aSeq k) (t + bSeq k / 2)) (fun s => (s - t)⁻¹) s -
        Set.indicator (Set.Icc 0 (t - bSeq k)) (fun s => (t - s)⁻¹) s) (Set.Icc (0 : ℝ) 1) :=
    hint2.sub hint1
  rw [lowFun_eq_indicators k t]
  simp only [Pi.sub_apply]
  rw [integral_sub hint21 hint3, integral_sub hint2 hint1]
  rw [setIntegral_indicator measurableSet_Icc, setIntegral_indicator measurableSet_Icc,
    setIntegral_indicator measurableSet_Icc]
  rw [Set.inter_eq_self_of_subset_right hI2_sub, Set.inter_eq_self_of_subset_right hI1_sub,
    Set.inter_eq_self_of_subset_right hI3_sub]
  have hJ2 : ∫ s in Set.Icc (t + 2 * aSeq k) (t + bSeq k / 2), (s - t)⁻¹ =
      Real.log ((bSeq k / 2) / (2 * aSeq k)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [intervalIntegral.integral_comp_sub_right (fun u => u⁻¹) t]
    simp only [add_sub_cancel_left]
    exact integral_inv_of_pos (by positivity) (by positivity)
  have hJ1 : ∫ s in Set.Icc 0 (t - bSeq k), (t - s)⁻¹ = Real.log (t / bSeq k) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht1_le]
    rw [intervalIntegral.integral_comp_sub_left (fun u => u⁻¹) t]
    simp only [sub_zero, sub_sub_cancel]
    exact integral_inv_of_pos hb_pos (by linarith [ht.1])
  have hJ3 : ∫ s in Set.Icc (t + bSeq k) 1, (s - t)⁻¹ = Real.log ((1 - t) / bSeq k) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht3_le]
    rw [intervalIntegral.integral_comp_sub_right (fun u => u⁻¹) t]
    simp only [add_sub_cancel_left]
    exact integral_inv_of_pos hb_pos (by linarith [ht.2])
  rw [hJ2, hJ1, hJ3]
  have hratio : (bSeq k / 2) / (2 * aSeq k) = (2 : ℝ) ^ (7 * 8 ^ k - 3) := by
    dsimp [aSeq, bSeq]
    have h1 : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have hexp : 8 ^ (k + 1) = (7 * 8 ^ k - 3) + (8 ^ k + 3) := by
      rw [pow_succ]; omega
    rw [one_div, inv_pow, inv_pow, hexp]
    field_simp
    rw [pow_add, pow_add]
    ring
  have hb1 : Real.log (t / bSeq k) ≤ ((8 : ℝ) ^ k + 1) * Real.log 2 :=
    log_div_bSeq_le k (by linarith [ht.1]) (by linarith [ht.2])
  have hb3 : Real.log ((1 - t) / bSeq k) ≤ ((8 : ℝ) ^ k + 1) * Real.log 2 :=
    log_div_bSeq_le k (by linarith [ht.2]) (by linarith [ht.1])
  have hlog2 : Real.log ((bSeq k / 2) / (2 * aSeq k)) = ((7 * 8 ^ k - 3 : ℕ) : ℝ) * Real.log 2 := by
    rw [hratio, Real.log_pow]
  rw [hlog2]
  have hcast : ((7 * 8 ^ k - 3 : ℕ) : ℝ) = 7 * (8 : ℝ) ^ k - 3 := by
    have h1 : 3 ≤ 7 * 8 ^ k := by
      have : 1 ≤ 8 ^ k := Nat.one_le_pow _ _ (by norm_num)
      omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [hcast]
  linarith

private lemma lowFun_integrableOn (k : ℕ) (t : ℝ) :
    IntegrableOn (lowFun k t) (Set.Icc (0 : ℝ) 1) := by
  have ha_pos := aSeq_pos k
  have hb_pos := bSeq_pos k
  have hint2 : IntegrableOn (Set.indicator (Set.Icc (t + 2 * aSeq k) (t + bSeq k / 2))
      (fun s => (s - t)⁻¹)) (Set.Icc (0 : ℝ) 1) :=
    ((integrableOn_inv_sub_left (by linarith)).integrable_indicator
      measurableSet_Icc).integrableOn
  have hint1 : IntegrableOn (Set.indicator (Set.Icc 0 (t - bSeq k))
      (fun s => (t - s)⁻¹)) (Set.Icc (0 : ℝ) 1) :=
    ((integrableOn_inv_sub_right (by linarith)).integrable_indicator
      measurableSet_Icc).integrableOn
  have hint3 : IntegrableOn (Set.indicator (Set.Icc (t + bSeq k) 1)
      (fun s => (s - t)⁻¹)) (Set.Icc (0 : ℝ) 1) :=
    ((integrableOn_inv_sub_left (by linarith)).integrable_indicator
      measurableSet_Icc).integrableOn
  rw [lowFun_eq_indicators k t]
  exact (hint2.sub hint1).sub hint3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254834.main) := by
  intro hmain
  obtain ⟨C, Λ, hbound⟩ := hmain phi phi_contDiffOn phi_diag phi_bounds
  let M : ℕ := Nat.ceil (max Λ (|C| + 10))
  let k : ℕ := M + 1
  have hM_lam : Λ ≤ (k : ℝ) := by
    have h1 : Λ ≤ max Λ (|C| + 10) := le_max_left _ _
    have h2 : max Λ (|C| + 10) ≤ (M : ℝ) := Nat.le_ceil _
    have h3 : (M : ℝ) ≤ (k : ℝ) := by norm_cast; omega
    linarith
  have hM_C : |C| + 10 ≤ (k : ℝ) := by
    have h1 : |C| + 10 ≤ max Λ (|C| + 10) := le_max_right _ _
    have h2 : max Λ (|C| + 10) ≤ (M : ℝ) := Nat.le_ceil _
    have h3 : (M : ℝ) ≤ (k : ℝ) := by norm_cast; omega
    linarith
  have h8k_ge : k ≤ 8 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
  have h2_8kp1 : k ≤ 2 ^ (8 ^ (k + 1)) := by
    have h1 : k ≤ 8 ^ (k + 1) := h8k_ge.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact h1.trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num)))
  have hlam : Λ ≤ lamSeq k := by
    have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ (8 ^ (k + 1)) := by exact_mod_cast h2_8kp1
    have hlam_eq : lamSeq k = (Real.pi / 2) * (2 : ℝ) ^ (8 ^ (k + 1)) := by
      dsimp [lamSeq, aSeq]
      rw [one_div, inv_pow, div_inv_eq_mul]
    rw [hlam_eq]
    calc
      Λ ≤ (k : ℝ) := hM_lam
      _ ≤ (2 : ℝ) ^ (8 ^ (k + 1)) := hk_pow
      _ = 1 * (2 : ℝ) ^ (8 ^ (k + 1)) := (one_mul _).symm
      _ ≤ (Real.pi / 2) * (2 : ℝ) ^ (8 ^ (k + 1)) := by gcongr
  have hfb := hbound (lamSeq k) hlam (fun _ => 1) measurable_const
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hf_norm : ∫ s in Set.Icc (0 : ℝ) 1, ((1 : ℝ) ^ 2) = 1 := by
    simp
  rw [hf_norm, mul_one] at hfb
  have hker_int : ∀ t, IntegrableOn (fun s => kernel (lamSeq k) t s * 1) (Set.Icc (0 : ℝ) 1) := by
    intro t
    refine IntegrableOn.of_bound ?_ ?_ (lamSeq k) ?_
    · exact measure_Icc_lt_top
    · exact ((kernel_measurable (lamSeq k)).comp (measurable_const.prodMk measurable_id)).mul
        measurable_const |>.aestronglyMeasurable
    · filter_upwards with s
      rw [mul_one, Real.norm_eq_abs]
      exact kernel_abs_le (lamSeq_pos k).le t s
  have hpt : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      (5 * (8 : ℝ) ^ k - 5) * Real.log 2 ≤
        ∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1 := by
    intro t ht
    calc
      (5 * (8 : ℝ) ^ k - 5) * Real.log 2 ≤ ∫ s in Set.Icc (0 : ℝ) 1, lowFun k t s :=
        integral_lowFun_lower k ht
      _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1 := by
        refine setIntegral_mono_on (lowFun_integrableOn k t) (hker_int t) measurableSet_Icc ?_
        intro s hs
        rw [mul_one]
        exact lowFun_le_kernel k hs
  have hL_pos : 0 ≤ (5 * (8 : ℝ) ^ k - 5) * Real.log 2 := by
    have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 8 (by norm_num)
    have h2 : 0 ≤ 5 * (8 : ℝ) ^ k - 5 := by linarith
    exact mul_nonneg h2 (Real.log_nonneg (by norm_num))
  have hsq_pt : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      ((5 * (8 : ℝ) ^ k - 5) * Real.log 2) ^ 2 ≤
        (∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1) ^ 2 := by
    intro t ht
    exact pow_le_pow_left₀ hL_pos (hpt t ht) 2
  have houter_sm : StronglyMeasurable (fun t =>
      ∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1) := by
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ => kernel (lamSeq k) p.1 p.2 * 1) :=
      ((kernel_measurable (lamSeq k)).mul measurable_const).stronglyMeasurable
    exact hsm.integral_prod_right' (ν := volume.restrict (Set.Icc (0 : ℝ) 1))
  have houter_int : IntegrableOn (fun t =>
      (∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1) ^ 2)
      (Set.Icc (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top (houter_sm.pow 2).aestronglyMeasurable
      ((lamSeq k) ^ 2) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_sq]
    have habs : |∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1| ≤
        lamSeq k := by
      have hvol : (volume.real (Set.Icc (0 : ℝ) 1)) = 1 := by simp [Real.volume_real_Icc]
      calc
        |∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1|
            = ‖∫ s in Set.Icc (0 : ℝ) 1, kernel (lamSeq k) t s * 1‖ := (Real.norm_eq_abs _).symm
        _ ≤ lamSeq k * volume.real (Set.Icc (0 : ℝ) 1) := by
            refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top ?_
            intro s _
            rw [mul_one, Real.norm_eq_abs]
            exact kernel_abs_le (lamSeq_pos k).le t s
        _ = lamSeq k := by rw [hvol, mul_one]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlower_int : (1 / 2 : ℝ) * ((5 * (8 : ℝ) ^ k - 5) * Real.log 2) ^ 2 ≤
      ∫ t in Set.Icc (0 : ℝ) 1,
        (∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1) ^ 2 := by
    calc
      (1 / 2 : ℝ) * ((5 * (8 : ℝ) ^ k - 5) * Real.log 2) ^ 2
          = ∫ _ in Set.Icc (1 / 4 : ℝ) (3 / 4), ((5 * (8 : ℝ) ^ k - 5) * Real.log 2) ^ 2 := by
            simp
            norm_num
      _ ≤ ∫ t in Set.Icc (1 / 4 : ℝ) (3 / 4),
            (∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1) ^ 2 :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
              (houter_int.mono_set hsub) measurableSet_Icc hsq_pt
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1,
            (∫ s in Set.Icc (0 : ℝ) 1, (Real.sin (lamSeq k * phi (t, s)) / |t - s|) * 1) ^ 2 :=
            setIntegral_mono_set houter_int
              (ae_of_all _ fun t => sq_nonneg _) (Filter.Eventually.of_forall fun t ht => hsub ht)
  have hbig : C ^ 2 < (1 / 2 : ℝ) * ((5 * (8 : ℝ) ^ k - 5) * Real.log 2) ^ 2 := by
    have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h8k_real : (k : ℝ) ≤ (8 : ℝ) ^ k := by exact_mod_cast h8k_ge
    have h8k8 : (8 : ℝ) ≤ (8 : ℝ) ^ k := by
      exact_mod_cast (show 8 ^ 1 ≤ 8 ^ k from Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1 : 4 * (|C| + 10) ≤ 5 * (8 : ℝ) ^ k - 5 := by linarith
    have hpos5 : 0 ≤ 5 * (8 : ℝ) ^ k - 5 := by linarith [abs_nonneg C]
    have h2 : 2 * (|C| + 10) ≤ (5 * (8 : ℝ) ^ k - 5) * Real.log 2 := by
      calc
        2 * (|C| + 10) = (4 * (|C| + 10)) * (1 / 2) := by ring
        _ ≤ (5 * (8 : ℝ) ^ k - 5) * (1 / 2) := by gcongr
        _ ≤ (5 * (8 : ℝ) ^ k - 5) * Real.log 2 := by gcongr
    have hC_sq : C ^ 2 = |C| ^ 2 := (sq_abs C).symm
    calc
      C ^ 2 = |C| ^ 2 := hC_sq
      _ < 2 * (|C| + 10) ^ 2 := by nlinarith [abs_nonneg C]
      _ = (1 / 2 : ℝ) * (2 * (|C| + 10)) ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ((5 * (8 : ℝ) ^ k - 5) * Real.log 2) ^ 2 := by gcongr
  linarith

end
