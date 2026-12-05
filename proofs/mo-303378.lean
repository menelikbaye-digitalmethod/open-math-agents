import OMAStatements.S_mo_303378
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace OMA.P_mo_303378

open OMA.S_mo_303378 Filter Topology

private def finPoch (t q : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1 - t * q ^ k)

private noncomputable def infPoch (t q : ℝ) : ℝ :=
  ∏' k : ℕ, (1 - t * q ^ k)

private lemma finPoch_q (q : ℝ) (n : ℕ) :
    finPoch q q n = qPochhammer q n := by
  simp only [finPoch, qPochhammer]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [pow_succ']

private lemma infPoch_q (q : ℝ) :
    infPoch q q = qPochhammerInf q := by
  simp only [infPoch, qPochhammerInf]
  congr 1; ext k; rw [pow_succ']

private lemma prod_one_sub_ge {a : ℕ → ℝ} {s : Finset ℕ}
    (ha0 : ∀ k ∈ s, 0 ≤ a k) (ha1 : ∀ k ∈ s, a k ≤ 1) :
    1 - ∑ k ∈ s, a k ≤ ∏ k ∈ s, (1 - a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks, Finset.prod_insert hks]
    have hk0 : 0 ≤ a k := ha0 k (Finset.mem_insert_self k s)
    have hk1 : a k ≤ 1 := ha1 k (Finset.mem_insert_self k s)
    have hs := ih (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
    have h1a : 0 ≤ 1 - a k := sub_nonneg.mpr hk1
    have h1 : (1 - a k) * (1 - ∑ j ∈ s, a j) ≤ (1 - a k) * ∏ j ∈ s, (1 - a j) :=
      mul_le_mul_of_nonneg_left hs h1a
    have h2 : 1 - (a k + ∑ j ∈ s, a j) ≤ (1 - a k) * (1 - ∑ j ∈ s, a j) := by
      have hsum : 0 ≤ ∑ j ∈ s, a j :=
        Finset.sum_nonneg fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
      nlinarith
    exact h2.trans h1

private lemma infPoch_hasProd {t q : ℝ} (hq : |q| < 1) :
    HasProd (fun k : ℕ => 1 - t * q ^ k) (infPoch t q) := by
  have hsum : Summable (fun k : ℕ => -t * q ^ k) :=
    (summable_geometric_of_abs_lt_one hq).mul_left (-t)
  have hmul : Multipliable (fun k : ℕ => 1 + -t * q ^ k) :=
    Real.multipliable_one_add_of_summable hsum
  have heq : (fun k : ℕ => 1 + -t * q ^ k) = fun k : ℕ => 1 - t * q ^ k := by
    ext k; ring
  rw [heq] at hmul
  exact hmul.hasProd

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ (1 - r)⁻¹ := by
  have h1 : (∑ k ∈ Finset.range m, r ^ k) * (1 - r) = 1 - r ^ m := by
    have h := geom_sum_mul r m
    linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [← one_div, le_div_iff₀ h1r, h1]
  exact sub_le_self _ (pow_nonneg hr0 m)

private lemma infPoch_pos {t q : ℝ} (ht : |t| < 1) (hq : |q| < 1) :
    0 < infPoch t q := by
  have hhp := infPoch_hasProd (t := t) hq
  have htend := hhp.tendsto_prod_nat
  have h1q : 0 < 1 - |q| := sub_pos.mpr hq
  have hK : ∃ K : ℕ, |t| * |q| ^ K / (1 - |q|) < 1 / 2 := by
    have hpow : Tendsto (fun K : ℕ => |t| * |q| ^ K / (1 - |q|)) atTop (nhds 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg q) hq
      simpa using (h0.const_mul |t|).div_const (1 - |q|)
    exact ((tendsto_order.1 hpow).2 (1 / 2) (by norm_num)).exists
  obtain ⟨K, hK⟩ := hK
  have hfinK : 0 < finPoch t q K := by
    refine Finset.prod_pos fun k _ => ?_
    have hlt1 : |t * q ^ k| < 1 := by
      rw [abs_mul, abs_pow]
      have hqk : |q| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg q) hq.le
      nlinarith [abs_nonneg t]
    linarith [abs_lt.mp hlt1]
  have hge : ∀ n : ℕ, K ≤ n → (1 / 2 : ℝ) * finPoch t q K ≤ finPoch t q n := by
    intro n hn
    have hsplit : finPoch t q n =
        finPoch t q K * ∏ k ∈ Finset.Ico K n, (1 - t * q ^ k) := by
      simp only [finPoch, ← Finset.prod_range_mul_prod_Ico _ hn]
    rw [hsplit, mul_comm (1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ hfinK.le
    have hle : ∏ k ∈ Finset.Ico K n, (1 - |t * q ^ k|) ≤
        ∏ k ∈ Finset.Ico K n, (1 - t * q ^ k) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro k _
        rw [abs_mul, abs_pow]
        have hqk : |q| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg q) hq.le
        have : |t| * |q| ^ k < 1 := by nlinarith [abs_nonneg t]
        linarith
      · intro k _
        linarith [le_abs_self (t * q ^ k)]
    have hsum_le : ∑ k ∈ Finset.Ico K n, |t * q ^ k| ≤ 1 / 2 := by
      calc ∑ k ∈ Finset.Ico K n, |t * q ^ k|
          = ∑ k ∈ Finset.Ico K n, |t| * |q| ^ k := by
              refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range (n - K), |t| * |q| ^ (K + k) := by
              have hinj : ∑ k ∈ Finset.Ico K n, |t| * |q| ^ k =
                  ∑ k ∈ Finset.range (n - K), |t| * |q| ^ (K + k) := by
                rw [Finset.sum_Ico_eq_sum_range]
              exact hinj.le
        _ = |t| * |q| ^ K * ∑ k ∈ Finset.range (n - K), |q| ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
        _ ≤ |t| * |q| ^ K * (1 - |q|)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact geom_sum_le_inv (abs_nonneg q) hq (n - K)
        _ = |t| * |q| ^ K / (1 - |q|) := by rw [div_eq_mul_inv]
        _ ≤ 1 / 2 := hK.le
    have hsub : 1 - ∑ k ∈ Finset.Ico K n, |t * q ^ k| ≤
        ∏ k ∈ Finset.Ico K n, (1 - |t * q ^ k|) := by
      refine prod_one_sub_ge (fun k _ => abs_nonneg _) (fun k _ => ?_)
      rw [abs_mul, abs_pow]
      have hqk : |q| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg q) hq.le
      nlinarith [abs_nonneg t]
    linarith
  have hlim : (1 / 2 : ℝ) * finPoch t q K ≤ infPoch t q :=
    ge_of_tendsto htend (eventually_atTop.mpr ⟨K, hge⟩)
  linarith

private lemma qPochhammer_pos {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    0 < qPochhammer q n := by
  refine Finset.prod_pos fun k _ => ?_
  have : q ^ (k + 1) ≤ |q| ^ (k + 1) := by
    rw [← abs_pow]
    exact le_abs_self _
  have : |q| ^ (k + 1) < 1 := pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k)
  linarith

private lemma qPochhammer_ge_abs_inf {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    qPochhammerInf |q| ≤ qPochhammer q n := by
  have h1 : qPochhammerInf |q| ≤ qPochhammer |q| n := by
    have hhp := infPoch_hasProd (t := |q|) (q := |q|) (by simpa using hq)
    rw [infPoch_q] at hhp
    have hanti : Antitone (qPochhammer |q|) := antitone_nat_of_succ_le fun m => by
      rw [qPochhammer, Finset.prod_range_succ, ← qPochhammer]
      have hnonneg : 0 ≤ qPochhammer |q| m := (qPochhammer_pos (by simpa using hq) m).le
      have hle1 : 1 - |q| ^ (m + 1) ≤ 1 := sub_le_self _ (pow_nonneg (abs_nonneg q) _)
      exact mul_le_of_le_one_right hnonneg hle1
    have hhp' : Tendsto (qPochhammer |q|) atTop (nhds (qPochhammerInf |q|)) := by
      have heq : (fun n => ∏ i ∈ Finset.range n, (1 - |q| * |q| ^ i)) = qPochhammer |q| :=
        funext (finPoch_q |q|)
      have ht := hhp.tendsto_prod_nat
      rw [heq] at ht
      exact ht
    exact hanti.le_of_tendsto hhp' n
  have h2 : qPochhammer |q| n ≤ qPochhammer q n := by
    refine Finset.prod_le_prod (fun k _ => ?_) (fun k _ => ?_)
    · have : |q| ^ (k + 1) < 1 := pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k)
      linarith
    · rw [← abs_pow]
      linarith [le_abs_self (q ^ (k + 1))]
  exact h1.trans h2

private lemma qPochhammer_le_exp {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    qPochhammer q n ≤ Real.exp (|q| / (1 - |q|)) := by
  have hle : qPochhammer q n ≤ ∏ k ∈ Finset.range n, Real.exp (|q| ^ (k + 1)) := by
    refine Finset.prod_le_prod (fun k _ => ?_) (fun k _ => ?_)
    · have : q ^ (k + 1) ≤ |q| ^ (k + 1) := by rw [← abs_pow]; exact le_abs_self _
      have : |q| ^ (k + 1) < 1 := pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k)
      linarith
    · have h1 : 1 - q ^ (k + 1) ≤ 1 + |q| ^ (k + 1) := by
        rw [← abs_pow]
        linarith [neg_le_abs (q ^ (k + 1))]
      have h2 : 1 + |q| ^ (k + 1) ≤ Real.exp (|q| ^ (k + 1)) := by
        linarith [Real.add_one_le_exp (|q| ^ (k + 1))]
      exact h1.trans h2
  rw [← Real.exp_sum] at hle
  refine hle.trans (Real.exp_le_exp.mpr ?_)
  calc ∑ k ∈ Finset.range n, |q| ^ (k + 1)
      = |q| * ∑ k ∈ Finset.range n, |q| ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    _ ≤ |q| * (1 - |q|)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
          exact geom_sum_le_inv (abs_nonneg q) hq n
    _ = |q| / (1 - |q|) := (div_eq_mul_inv _ _).symm

private noncomputable def eulerSeries (q t : ℝ) : ℝ :=
  ∑' k : ℕ, t ^ k / qPochhammer q k

private lemma summable_eulerSeries {q t : ℝ} (hq : |q| < 1) (ht : |t| < 1) :
    Summable (fun k : ℕ => t ^ k / qPochhammer q k) := by
  have hPpos : 0 < qPochhammerInf |q| := by
    rw [← infPoch_q]
    exact infPoch_pos (by simpa using hq) (by simpa using hq)
  refine Summable.of_norm_bounded (g := fun k : ℕ => (qPochhammerInf |q|)⁻¹ * |t| ^ k)
    ((summable_geometric_of_abs_lt_one (by simpa using ht)).mul_left _) fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (qPochhammer_pos hq k), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hPpos (qPochhammer_ge_abs_inf hq k)) (pow_nonneg (abs_nonneg t) k)

private lemma eulerSeries_func_eq {q t : ℝ} (hq : |q| < 1) (ht : |t| < 1) :
    (1 - t) * eulerSeries q t = eulerSeries q (q * t) := by
  have hs1 := summable_eulerSeries hq ht
  have hqt : |q * t| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg q, abs_nonneg t]
  have hs2 := summable_eulerSeries hq hqt
  have hsub : eulerSeries q t - eulerSeries q (q * t) =
      ∑' k : ℕ, (t ^ k - (q * t) ^ k) / qPochhammer q k := by
    rw [eulerSeries, eulerSeries, ← hs1.tsum_sub hs2]
    refine tsum_congr fun k => by ring
  have hshift : ∑' k : ℕ, (t ^ k - (q * t) ^ k) / qPochhammer q k =
      t * eulerSeries q t := by
    have hsumm_diff : Summable (fun k : ℕ => (t ^ k - (q * t) ^ k) / qPochhammer q k) := by
      simpa only [sub_div] using hs1.sub hs2
    rw [hsumm_diff.tsum_eq_zero_add]
    simp only [pow_zero, sub_self, zero_div, zero_add]
    have hterm : (fun k : ℕ => (t ^ (k + 1) - (q * t) ^ (k + 1)) / qPochhammer q (k + 1)) =
        fun k : ℕ => t * (t ^ k / qPochhammer q k) := by
      ext k
      rw [qPochhammer, Finset.prod_range_succ, ← qPochhammer, mul_pow]
      have hne : 1 - q ^ (k + 1) ≠ 0 := by
        have : |q| ^ (k + 1) < 1 := pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k)
        linarith [abs_lt.mp (by rwa [abs_pow] : |q ^ (k + 1)| < 1)]
      have hqne : qPochhammer q k ≠ 0 := (qPochhammer_pos hq k).ne'
      field_simp [hne, hqne]
      ring
    rw [hterm, tsum_mul_left, eulerSeries]
  linarith

private lemma eulerSeries_tendsto_zero_aux (q Pabs : ℝ) (hPpos : 0 < Pabs)
    (eul : ℝ → ℝ)
    (hs_fn : ∀ u, |u| < 1 → Summable (fun k : ℕ => u ^ (k + 1) / qPochhammer q (k + 1)))
    (hsplit_fn : ∀ u, |u| < 1 → eul u - 1 = ∑' k : ℕ, u ^ (k + 1) / qPochhammer q (k + 1))
    (hqpos : ∀ k, 0 < qPochhammer q k)
    (hP : ∀ k : ℕ, Pabs ≤ qPochhammer q k) :
    Tendsto eul (nhds 0) (nhds 1) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (ε * Pabs / 2),
    lt_min (by norm_num) (div_pos (mul_pos hε hPpos) (by norm_num)), ?_⟩
  intro u hu
  rw [Real.dist_eq, sub_zero] at hu
  rw [Real.dist_eq]
  have hu12 : |u| < 1 / 2 := hu.trans_le (min_le_left _ _)
  have hu_eps : |u| < ε * Pabs / 2 := hu.trans_le (min_le_right _ _)
  have hu1 : |u| < 1 := by linarith
  rw [hsplit_fn u hu1]
  have hs_tail := hs_fn u hu1
  have hs_dom : Summable (fun k : ℕ => |u| ^ (k + 1) / Pabs) := by
    have : (fun k : ℕ => |u| ^ (k + 1) / Pabs) = fun k : ℕ => (|u| / Pabs) * |u| ^ k := by
      ext k; rw [pow_succ']; ring
    rw [this]
    exact (summable_geometric_of_abs_lt_one (by simpa using hu1)).mul_left _
  have hle : |∑' k : ℕ, u ^ (k + 1) / qPochhammer q (k + 1)| ≤
      ∑' k : ℕ, |u| ^ (k + 1) / Pabs := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hs_tail.norm).trans
      (hs_tail.norm.tsum_le_tsum (fun k => ?_) hs_dom)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (hqpos (k + 1))]
    exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg u) _) hPpos (hP (k + 1))
  have hsum_dom : ∑' k : ℕ, |u| ^ (k + 1) / Pabs = (|u| / Pabs) * (1 - |u|)⁻¹ := by
    have : (fun k : ℕ => |u| ^ (k + 1) / Pabs) = fun k : ℕ => (|u| / Pabs) * |u| ^ k := by
      ext k; rw [pow_succ']; ring
    rw [this, tsum_mul_left, tsum_geometric_of_abs_lt_one (by simpa using hu1)]
  rw [hsum_dom] at hle
  have hinv : (1 - |u|)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  have hbound : (|u| / Pabs) * (1 - |u|)⁻¹ ≤ 2 * |u| / Pabs := by
    calc (|u| / Pabs) * (1 - |u|)⁻¹
        ≤ (|u| / Pabs) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * |u| / Pabs := by ring
  have hlt : 2 * |u| / Pabs < ε := by
    rw [div_lt_iff₀ hPpos]
    linarith
  exact (hle.trans hbound).trans_lt hlt

private lemma eulerSeries_tendsto_zero {q : ℝ} (hq : |q| < 1) :
    Tendsto (eulerSeries q) (nhds 0) (nhds 1) := by
  have hPpos : 0 < qPochhammerInf |q| := by
    rw [← infPoch_q]
    exact infPoch_pos (by simpa using hq) (by simpa using hq)
  have hsplit_fn : ∀ u, |u| < 1 →
      eulerSeries q u - 1 = ∑' k : ℕ, u ^ (k + 1) / qPochhammer q (k + 1) := by
    intro u hu
    have hs := summable_eulerSeries hq hu
    have h0 : u ^ 0 / qPochhammer q 0 = 1 := by
      change u ^ 0 / (∏ k ∈ Finset.range 0, (1 - q ^ (k + 1))) = 1
      norm_num
    rw [eulerSeries, hs.tsum_eq_zero_add, h0, add_sub_cancel_left]
  exact eulerSeries_tendsto_zero_aux q (qPochhammerInf |q|) hPpos (eulerSeries q)
    (fun u hu => (summable_nat_add_iff (f := fun k : ℕ => u ^ k / qPochhammer q k) 1).mpr
      (summable_eulerSeries hq hu))
    hsplit_fn (qPochhammer_pos hq) (qPochhammer_ge_abs_inf hq)

private lemma euler_identity {q t : ℝ} (hq : |q| < 1) (ht : |t| < 1) :
    eulerSeries q t = (infPoch t q)⁻¹ := by
  have hind : ∀ N : ℕ, finPoch t q N * eulerSeries q t = eulerSeries q (q ^ N * t) := by
    intro N
    induction N with
    | zero => simp [finPoch]
    | succ N ih =>
      rw [finPoch, Finset.prod_range_succ, ← finPoch, mul_assoc, mul_comm (1 - t * q ^ N),
        ← mul_assoc, ih, pow_succ, mul_assoc]
      have hqt : |q ^ N * t| < 1 := by
        rw [abs_mul, abs_pow]
        have : |q| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg q) hq.le
        nlinarith [abs_nonneg t]
      have hfe := eulerSeries_func_eq hq hqt
      rw [mul_comm (1 - q ^ N * t)] at hfe
      rw [show q ^ N * (q * t) = q * (q ^ N * t) by ring, ← hfe]
      ring
  have hlim1 : Tendsto (fun N : ℕ => finPoch t q N * eulerSeries q t) atTop
      (nhds (infPoch t q * eulerSeries q t)) :=
    (infPoch_hasProd hq).tendsto_prod_nat.mul_const _
  have hlim2 : Tendsto (fun N : ℕ => eulerSeries q (q ^ N * t)) atTop (nhds 1) := by
    refine (eulerSeries_tendsto_zero hq).comp ?_
    have h0 : Tendsto (fun N : ℕ => |q| ^ N) atTop (nhds (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg q) hq
    have h0n : Tendsto (fun N : ℕ => -|q| ^ N) atTop (nhds (0 : ℝ)) := by
      have h := h0.neg
      rwa [neg_zero] at h
    have hpow : Tendsto (fun N : ℕ => q ^ N) atTop (nhds (0 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le h0n h0
        (fun N => by rw [← abs_pow]; exact neg_le.mp (neg_le_abs (q ^ N)))
        (fun N => by rw [← abs_pow]; exact le_abs_self (q ^ N))
    simpa using hpow.mul_const t
  have hlim2' : Tendsto (fun N : ℕ => finPoch t q N * eulerSeries q t) atTop (nhds 1) :=
    hlim2.congr (fun N => (hind N).symm)
  have heq : infPoch t q * eulerSeries q t = 1 := tendsto_nhds_unique hlim1 hlim2'
  have hpos : infPoch t q ≠ 0 := (infPoch_pos ht hq).ne'
  exact eq_inv_of_mul_eq_one_right heq

private lemma qPochhammerInf_split {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    qPochhammerInf q = qPochhammer q n * infPoch (q ^ (n + 1)) q := by
  rw [← infPoch_q]
  have h1 : Tendsto (fun m : ℕ => finPoch q q (m + n)) atTop (nhds (infPoch q q)) :=
    (infPoch_hasProd hq).tendsto_prod_nat.comp (tendsto_add_atTop_nat n)
  have h2 : Tendsto (fun m : ℕ => qPochhammer q n * finPoch (q ^ (n + 1)) q m) atTop
      (nhds (qPochhammer q n * infPoch (q ^ (n + 1)) q)) :=
    (infPoch_hasProd hq).tendsto_prod_nat.const_mul _
  have heq : ∀ m : ℕ, finPoch q q (m + n) = qPochhammer q n * finPoch (q ^ (n + 1)) q m := by
    intro m
    rw [add_comm m n]
    simp only [finPoch, qPochhammer, Finset.prod_range_add]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => by rw [pow_succ']
    · refine Finset.prod_congr rfl fun k _ => ?_
      ring_nf
  exact tendsto_nhds_unique h1 (h2.congr (fun m => (heq m).symm))

private lemma qPochhammer_sub_inf_eq {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    qPochhammer q n - qPochhammerInf q =
      qPochhammerInf q *
        ∑' k : ℕ, (q ^ (k + 1) / qPochhammer q (k + 1)) * (q ^ (k + 1)) ^ n := by
  have hqpow : |q ^ (n + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero n)
  have hinf_pos : 0 < infPoch (q ^ (n + 1)) q := infPoch_pos hqpow hq
  have hP_pos : 0 < qPochhammerInf q := by
    rw [← infPoch_q]
    exact infPoch_pos hq hq
  have hsplit := qPochhammerInf_split hq n
  have hdiv : qPochhammer q n / qPochhammerInf q = eulerSeries q (q ^ (n + 1)) := by
    rw [euler_identity hq hqpow, hsplit]
    have hP0 : qPochhammerInf q ≠ 0 := hP_pos.ne'
    have hinf0 : infPoch (q ^ (n + 1)) q ≠ 0 := hinf_pos.ne'
    have hq0 : qPochhammer q n ≠ 0 := (qPochhammer_pos hq n).ne'
    field_simp [hq0, hinf0]
  have hs := summable_eulerSeries hq hqpow
  rw [eulerSeries, hs.tsum_eq_zero_add, pow_zero] at hdiv
  have hqP0 : qPochhammer q 0 = 1 := Finset.prod_range_zero _
  rw [hqP0, div_one] at hdiv
  have hsub : qPochhammer q n / qPochhammerInf q - 1 =
      ∑' k : ℕ, (q ^ (k + 1) / qPochhammer q (k + 1)) * (q ^ (k + 1)) ^ n := by
    rw [hdiv, add_sub_cancel_left]
    refine tsum_congr fun k => ?_
    rw [← pow_mul, ← pow_mul, mul_comm (n + 1) (k + 1), pow_mul, pow_succ', mul_div_right_comm,
      ← pow_mul]
  calc qPochhammer q n - qPochhammerInf q
      = qPochhammerInf q * (qPochhammer q n / qPochhammerInf q - 1) := by
          field_simp [hP_pos.ne']
    _ = qPochhammerInf q *
          ∑' k : ℕ, (q ^ (k + 1) / qPochhammer q (k + 1)) * (q ^ (k + 1)) ^ n := by
          rw [hsub]

private lemma qPochhammer_sub_inf_bound {q : ℝ} (hq : |q| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |qPochhammer q n - qPochhammerInf q| ≤ C * |q| ^ n := by
  have hPabs : 0 < qPochhammerInf |q| := by
    rw [← infPoch_q]
    exact infPoch_pos (by simpa using hq) (by simpa using hq)
  have hPpos : 0 < qPochhammerInf q := by
    rw [← infPoch_q]
    exact infPoch_pos hq hq
  refine ⟨qPochhammerInf q * (|q| / (qPochhammerInf |q| * (1 - |q|))), by positivity, fun n => ?_⟩
  rw [qPochhammer_sub_inf_eq hq n, abs_mul, abs_of_pos hPpos, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hPpos.le
  have hqpow : |q ^ (n + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero n)
  have hs_orig : Summable (fun k : ℕ => (q ^ (k + 1) / qPochhammer q (k + 1)) * (q ^ (k + 1)) ^ n) := by
    have hs := (summable_nat_add_iff 1).mpr (summable_eulerSeries hq hqpow)
    refine hs.congr fun k => ?_
    rw [← pow_mul, ← pow_mul, mul_comm (n + 1) (k + 1), pow_mul, pow_succ', mul_div_right_comm,
      ← pow_mul]
  have hs_dom : Summable (fun k : ℕ => (|q| ^ n / qPochhammerInf |q|) * |q| ^ (k + 1)) := by
    have : (fun k : ℕ => (|q| ^ n / qPochhammerInf |q|) * |q| ^ (k + 1)) =
        fun k : ℕ => (|q| ^ n / qPochhammerInf |q| * |q|) * |q| ^ k := by
      ext k; rw [pow_succ']; ring
    rw [this]
    exact (summable_geometric_of_abs_lt_one (by simpa using hq)).mul_left _
  have hle : |∑' k : ℕ, (q ^ (k + 1) / qPochhammer q (k + 1)) * (q ^ (k + 1)) ^ n| ≤
      ∑' k : ℕ, (|q| ^ n / qPochhammerInf |q|) * |q| ^ (k + 1) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hs_orig.norm).trans
      (hs_orig.norm.tsum_le_tsum (fun k => ?_) hs_dom)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow, abs_pow,
      abs_of_pos (qPochhammer_pos hq (k + 1))]
    have hpow_le : (|q| ^ (k + 1)) ^ n ≤ |q| ^ n :=
      pow_le_pow_left₀ (pow_nonneg (abs_nonneg q) _)
        (pow_le_of_le_one (abs_nonneg q) hq.le (Nat.succ_ne_zero k)) n
    calc |q| ^ (k + 1) / qPochhammer q (k + 1) * (|q| ^ (k + 1)) ^ n
        ≤ |q| ^ (k + 1) / qPochhammerInf |q| * |q| ^ n := by
            refine mul_le_mul ?_ hpow_le (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg q) _) hPabs
              (qPochhammer_ge_abs_inf hq (k + 1))
      _ = (|q| ^ n / qPochhammerInf |q|) * |q| ^ (k + 1) := by ring
  have hsum_dom : ∑' k : ℕ, (|q| ^ n / qPochhammerInf |q|) * |q| ^ (k + 1) =
      (|q| / (qPochhammerInf |q| * (1 - |q|))) * |q| ^ n := by
    have : (fun k : ℕ => (|q| ^ n / qPochhammerInf |q|) * |q| ^ (k + 1)) =
        fun k : ℕ => (|q| ^ n / qPochhammerInf |q| * |q|) * |q| ^ k := by
      ext k; rw [pow_succ']; ring
    rw [this, tsum_mul_left, tsum_geometric_of_abs_lt_one (by simpa using hq)]
    field_simp [hPabs.ne']
  exact hle.trans_eq hsum_dom

private noncomputable def hSeries (q x : ℝ) : ℝ :=
  ∑' n : ℕ, (qPochhammer q n - qPochhammerInf q) * x ^ n

private lemma hSeries_at_one {q : ℝ} (hq : |q| < 1) :
    hSeries q 1 =
      qPochhammerInf q * ∑' k : ℕ, q ^ (k + 1) / (qPochhammer q (k + 1) * (1 - q ^ (k + 1))) := by
  simp only [hSeries, one_pow, mul_one]
  simp_rw [qPochhammer_sub_inf_eq hq]
  have hPpos : 0 < qPochhammerInf q := by
    rw [← infPoch_q]; exact infPoch_pos hq hq
  have hPabs : 0 < qPochhammerInf |q| := by
    rw [← infPoch_q]; exact infPoch_pos (by simpa using hq) (by simpa using hq)
  let f2 : ℕ → ℕ → ℝ := fun n k =>
    (q ^ (k + 1) / qPochhammer q (k + 1)) * (q ^ (k + 1)) ^ n
  have ha_summ : Summable (Function.uncurry f2) := by
    refine Summable.of_norm_bounded (g := fun nk : ℕ × ℕ =>
        |q| ^ nk.1 * (|q| ^ (nk.2 + 1) / qPochhammerInf |q|)) ?_ fun nk => ?_
    · have hprod : Summable (fun k : ℕ => |q| ^ (k + 1) / qPochhammerInf |q|) := by
        have : (fun k : ℕ => |q| ^ (k + 1) / qPochhammerInf |q|) =
            fun k : ℕ => (|q| / qPochhammerInf |q|) * |q| ^ k := by
          ext k; rw [pow_succ']; ring
        rw [this]
        exact (summable_geometric_of_abs_lt_one (by simpa using hq)).mul_left _
      have hgeom : Summable (fun n : ℕ => |q| ^ n) :=
        summable_geometric_of_abs_lt_one (by simpa using hq)
      exact hgeom.mul_of_nonneg hprod (fun _ => pow_nonneg (abs_nonneg q) _)
        (fun _ => div_nonneg (pow_nonneg (abs_nonneg q) _) hPabs.le)
    · simp only [Function.uncurry, f2, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (qPochhammer_pos hq (nk.2 + 1))]
      have h1 : (|q| ^ (nk.2 + 1)) ^ nk.1 ≤ |q| ^ nk.1 :=
        pow_le_pow_left₀ (pow_nonneg (abs_nonneg q) _)
          (pow_le_of_le_one (abs_nonneg q) hq.le (Nat.succ_ne_zero nk.2)) nk.1
      rw [mul_comm (|q| ^ nk.1)]
      refine mul_le_mul ?_ h1 (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg q) _) hPabs
        (qPochhammer_ge_abs_inf hq (nk.2 + 1))
  rw [tsum_mul_left]
  congr 1
  change ∑' n, ∑' k, f2 n k = _
  rw [← Summable.tsum_comm ha_summ]
  refine tsum_congr fun k => ?_
  have hklt : |q ^ (k + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k)
  simp only [f2]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hklt]
  have hk1 : 1 - q ^ (k + 1) ≠ 0 := by
    linarith [abs_lt.mp hklt]
  have hqk : qPochhammer q (k + 1) ≠ 0 := (qPochhammer_pos hq (k + 1)).ne'
  field_simp [hk1, hqk]

private lemma hSeries_analyticAt_one {q : ℝ} (hq : |q| < 1) :
    AnalyticAt ℝ (hSeries q) 1 := by
  obtain ⟨C, hC0, hC⟩ := qPochhammer_sub_inf_bound hq
  let c : ℕ → ℝ := fun n => qPochhammer q n - qPochhammerInf q
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  let r₀ : NNReal := ⟨if q = 0 then 2 else |q|⁻¹, by split_ifs <;> positivity⟩
  have hr₀_gt1 : (1 : ℝ) < (r₀ : ℝ) := by
    change (1 : ℝ) < if q = 0 then 2 else |q|⁻¹
    by_cases hq0 : q = 0
    · rw [if_pos hq0]; norm_num
    · rw [if_neg hq0]
      exact (one_lt_inv₀ (abs_pos.mpr hq0)).mpr hq
  have hbound : ∀ n : ℕ, ‖p n‖ * (r₀ : ℝ) ^ n ≤ C := by
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    by_cases hq0 : q = 0
    · have hcn : |c n| ≤ C * (0 : ℝ) ^ n := by simpa [c, hq0] using hC n
      rcases eq_or_ne n 0 with rfl | hn
      · simpa using hcn
      · have : |c n| = 0 := by
          have : |c n| ≤ 0 := by simpa [hn] using hcn
          exact le_antisymm this (abs_nonneg _)
        rw [this, zero_mul]
        exact hC0
    · have hqabs : 0 < |q| := abs_pos.mpr hq0
      have hr : (r₀ : ℝ) = |q|⁻¹ := by
        change (if q = 0 then 2 else |q|⁻¹) = |q|⁻¹
        rw [if_neg hq0]
      rw [hr, inv_pow]
      calc |c n| * (|q| ^ n)⁻¹
          ≤ (C * |q| ^ n) * (|q| ^ n)⁻¹ :=
            mul_le_mul_of_nonneg_right (hC n) (by positivity)
        _ = C := by
            rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hqabs.ne'), mul_one]
  have hrad : (r₀ : ENNReal) ≤ p.radius := p.le_radius_of_bound C hbound
  have hr₀_pos : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (by linarith))) hrad
  have hfps : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hr₀_pos
  have h1_mem : (1 : ℝ) ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    have h1lt : (1 : ENNReal) < (r₀ : ENNReal) := by
      exact_mod_cast (by exact_mod_cast hr₀_gt1 : (1 : NNReal) < r₀)
    simpa [enorm] using h1lt.trans_le hrad
  have hana : AnalyticAt ℝ p.sum 1 := hfps.analyticAt_of_mem h1_mem
  have hsum_eq : p.sum = hSeries q := by
    ext x
    simp only [FormalMultilinearSeries.sum, hSeries, p,
      FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, c]
  rwa [hsum_eq] at hana

private lemma f_eq_on_Ioo {q x : ℝ} (hq : |q| < 1) (hx : |x| < 1) :
    f q x = (qPochhammerInf q + (1 - x) * hSeries q x) / (1 - x) := by
  have hPpos : 0 < qPochhammerInf q := by
    rw [← infPoch_q]; exact infPoch_pos hq hq
  have hM : ∀ n : ℕ, qPochhammer q n ≤ Real.exp (|q| / (1 - |q|)) := qPochhammer_le_exp hq
  have hs_f : Summable (fun n : ℕ => qPochhammer q n * x ^ n) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ => Real.exp (|q| / (1 - |q|)) * |x| ^ n)
      ((summable_geometric_of_abs_lt_one (by simpa using hx)).mul_left _) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (qPochhammer_pos hq n)]
    exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (abs_nonneg x) n)
  have hs_P : Summable (fun n : ℕ => qPochhammerInf q * x ^ n) :=
    (summable_geometric_of_abs_lt_one (by simpa using hx)).mul_left _
  have hsub : f q x - qPochhammerInf q / (1 - x) = hSeries q x := by
    have hgeom : qPochhammerInf q / (1 - x) = ∑' n : ℕ, qPochhammerInf q * x ^ n := by
      rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by simpa using hx), div_eq_mul_inv]
    rw [f, hgeom, ← hs_f.tsum_sub hs_P, hSeries]
    refine tsum_congr fun n => by ring
  have h1x : 1 - x ≠ 0 := by linarith [abs_lt.mp hx]
  rw [← hsub]
  field_simp [h1x]
  ring

end OMA.P_mo_303378

open OMA.S_mo_303378 OMA.P_mo_303378 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_303378.main := by
  intro q hq
  have hPpos : 0 < qPochhammerInf q := by
    rw [← infPoch_q]; exact infPoch_pos hq hq
  have hPne : qPochhammerInf q ≠ 0 := hPpos.ne'
  have hh_ana : AnalyticAt ℝ (hSeries q) 1 := hSeries_analyticAt_one hq
  let D : ℝ → ℝ := fun x => qPochhammerInf q + (1 - x) * hSeries q x
  let G : ℝ → ℝ := fun x => (1 - x) / D x
  have hD_ana : AnalyticAt ℝ D 1 :=
    analyticAt_const.add ((analyticAt_const.sub analyticAt_id).mul hh_ana)
  have hD1 : D 1 = qPochhammerInf q := by simp [D]
  have hG_ana : AnalyticAt ℝ G 1 :=
    (analyticAt_const.sub analyticAt_id).div hD_ana (by rwa [hD1])
  have hD_cont : ContinuousAt D 1 := hD_ana.continuousAt
  have hD_pos_near : ∀ᶠ x in nhds 1, 0 < D x :=
    hD_cont.eventually (Ioi_mem_nhds (by rwa [hD1]))
  have h_eq_near : ∀ᶠ x in nhdsWithin 1 (Set.Iio 1),
      deriv (g q) x = deriv G x ∧ deriv (deriv (g q)) x = deriv (deriv G) x := by
    have hnb : ∀ᶠ x in nhds 1, 0 < D x ∧ x ∈ Set.Ioo (-1 : ℝ) 2 :=
      hD_pos_near.and (Ioo_mem_nhds (by norm_num) (by norm_num))
    rw [eventually_nhds_iff] at hnb
    obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := hnb
    have hV_open : IsOpen (U ∩ Set.Ioo (-1 : ℝ) 1) := hU_open.inter isOpen_Ioo
    have hgG_on_V : ∀ y ∈ U ∩ Set.Ioo (-1 : ℝ) 1, g q y = G y := by
      intro y hy
      have hyD : 0 < D y := (hU_sub y hy.1).1
      have hy_abs : |y| < 1 := abs_lt.mpr hy.2
      have h1y : 1 - y ≠ 0 := by linarith [hy.2.2]
      rw [g, f_eq_on_Ioo hq hy_abs, inv_div]
    have hUIio : U ∩ Set.Ioo (-1 : ℝ) 2 ∈ nhdsWithin 1 (Set.Iio 1) :=
      nhdsWithin_le_nhds ((hU_open.inter isOpen_Ioo).mem_nhds ⟨hU_mem, by norm_num, by norm_num⟩)
    filter_upwards [hUIio, self_mem_nhdsWithin] with x hx hxIio
    have hxV : x ∈ U ∩ Set.Ioo (-1 : ℝ) 1 := ⟨hx.1, hx.2.1, hxIio⟩
    have hfeq : g q =ᶠ[nhds x] G :=
      Filter.eventuallyEq_of_mem (hV_open.mem_nhds hxV) hgG_on_V
    exact ⟨Filter.EventuallyEq.deriv_eq hfeq, Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.deriv hfeq)⟩
  have hD_deriv1 : HasDerivAt D (-hSeries q 1) 1 := by
    have hh_d := hh_ana.differentiableAt.hasDerivAt
    have hmul := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1)).fun_mul hh_d
    have hadd := (hasDerivAt_const (1 : ℝ) (qPochhammerInf q)).fun_add hmul
    refine hadd.congr_deriv ?_
    simp
  have hD_deriv1_eq : deriv D 1 = -hSeries q 1 := hD_deriv1.deriv
  have hG_deriv1 : HasDerivAt G (-(qPochhammerInf q)⁻¹) 1 := by
    have hsub : HasDerivAt (fun i : ℝ => 1 - i) (-1) 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1)
    have hdiv := hsub.fun_div hD_deriv1 (by rwa [hD1])
    refine hdiv.congr_deriv ?_
    rw [hD1]
    field_simp [hPne]
    ring
  have hG_deriv1_eq : deriv G 1 = -(qPochhammerInf q)⁻¹ := hG_deriv1.deriv
  have hG_deriv_eq_near : deriv G =ᶠ[nhds 1]
      fun x => -(D x)⁻¹ - (1 - x) * (deriv D x / (D x) ^ 2) := by
    have hD_ana_near := hD_ana.eventually_analyticAt
    filter_upwards [hD_pos_near, hD_ana_near] with x hxD hx_ana
    have hsub : HasDerivAt (fun i : ℝ => 1 - i) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hdiv := hsub.fun_div hx_ana.differentiableAt.hasDerivAt hxD.ne'
    rw [hdiv.deriv]
    field_simp [hxD.ne']
  have hG_deriv2 : HasDerivAt (fun x => -(D x)⁻¹ - (1 - x) * (deriv D x / (D x) ^ 2))
      (2 * deriv D 1 / (D 1) ^ 2) 1 := by
    have hD_diff : DifferentiableAt ℝ D 1 := hD_ana.differentiableAt
    have hinv : HasDerivAt (fun x => -(D x)⁻¹) (deriv D 1 / (D 1) ^ 2) 1 := by
      have hi := (hD_diff.hasDerivAt.inv (by rwa [hD1])).neg
      refine hi.congr_deriv ?_
      ring
    have hq_ana : AnalyticAt ℝ (fun x => deriv D x / (D x) ^ 2) 1 :=
      hD_ana.deriv.div (hD_ana.pow 2) (by rw [hD1]; exact pow_ne_zero 2 hPne)
    have hprod : HasDerivAt (fun x => (1 - x) * (deriv D x / (D x) ^ 2))
        (-(deriv D 1 / (D 1) ^ 2)) 1 := by
      have h1x : HasDerivAt (fun i : ℝ => 1 - i) (-1) 1 := by
        simpa using (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1)
      have hp := h1x.fun_mul hq_ana.differentiableAt.hasDerivAt
      refine hp.congr_deriv ?_
      ring
    refine (hinv.fun_sub hprod).congr_deriv ?_
    ring
  have hG_deriv2_eq : deriv (deriv G) 1 =
      -2 / qPochhammerInf q *
        ∑' k : ℕ, q ^ (k + 1) / (qPochhammer q (k + 1) * (1 - q ^ (k + 1))) := by
    rw [hG_deriv_eq_near.deriv_eq, hG_deriv2.deriv, hD_deriv1_eq, hD1, hSeries_at_one hq]
    field_simp [hPne]
  have ht1 : Tendsto (deriv G) (nhdsWithin 1 (Set.Iio 1)) (nhds (-(qPochhammerInf q)⁻¹)) := by
    rw [← hG_deriv1_eq]
    exact hG_ana.deriv.continuousAt.continuousWithinAt.tendsto
  have ht2 : Tendsto (deriv (deriv G)) (nhdsWithin 1 (Set.Iio 1))
      (nhds (-2 / qPochhammerInf q *
        ∑' k : ℕ, q ^ (k + 1) / (qPochhammer q (k + 1) * (1 - q ^ (k + 1))))) := by
    rw [← hG_deriv2_eq]
    exact hG_ana.deriv.deriv.continuousAt.continuousWithinAt.tendsto
  exact ⟨ht1.congr' (h_eq_near.mono fun _ h => h.1.symm),
    ht2.congr' (h_eq_near.mono fun _ h => h.2.symm)⟩
