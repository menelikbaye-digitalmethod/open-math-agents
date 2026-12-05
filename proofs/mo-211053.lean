import OMAStatements.S_mo_211053
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The two limits are evaluated using the same ratio of products with base
$q^4$. For the octic fraction, a series with quadratic exponents satisfies
the continuant recurrence. For the proposed fraction, a contiguous relation
gives the recurrence, and the even and odd parts of a product determine the
two initial series values.
-/

open Filter Topology Finset
open OMA.S_mo_211053

namespace OMA
namespace Octic

noncomputable section

/-- The first `n` factors of the $q$-Pochhammer product with base `r`. -/
private def qp (r z : ℂ) (n : ℕ) : ℂ :=
  ∏ i ∈ range n, (1 - z * r ^ i)

private def pp (r z : ℂ) : ℂ :=
  limUnder atTop (qp r z)

private theorem qp_zero (r z : ℂ) : qp r z 0 = 1 := by simp [qp]

private theorem qp_last (r z : ℂ) (n : ℕ) :
    qp r z (n + 1) = qp r z n * (1 - z * r ^ n) := by
  simp [qp, prod_range_succ]

private theorem qp_first (r z : ℂ) (n : ℕ) :
    qp r z (n + 1) = (1 - z) * qp r (z * r) n := by
  simp only [qp, prod_range_succ', pow_zero, mul_one, pow_succ']
  rw [mul_comm]
  simp only [mul_assoc]

private theorem qp_two (r z : ℂ) (n : ℕ) :
    qp r z (2 * n) = qp (r ^ 2) z n * qp (r ^ 2) (z * r) n := by
  induction n with
  | zero => simp [qp_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [qp_last, qp_last, ih, qp_last, qp_last, pow_succ, pow_mul]
    ring

private theorem qp_pair (r z : ℂ) (n : ℕ) :
    qp r z n * qp r (-z) n = qp (r ^ 2) (z ^ 2) n := by
  induction n with
  | zero => simp [qp_zero]
  | succ n ih =>
    rw [qp_last, qp_last, qp_last, ← ih, ← pow_mul, Nat.mul_comm 2 n, pow_mul]
    ring

private theorem qp_cont (r : ℂ) (n : ℕ) : Continuous (fun z => qp r z n) := by
  unfold qp
  fun_prop

private theorem geom (r : ℂ) (hr : ‖r‖ < 1) (C : ℝ) :
    Summable (fun n : ℕ => C * ‖r‖ ^ n) :=
  (summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left C

private theorem finite_product_bound (r : ℂ) (hr : ‖r‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ n, ‖qp r z n‖ ≤ M := by
  let M := Real.exp (∑' i : ℕ, R * ‖r‖ ^ i)
  refine ⟨M, Real.exp_pos _, fun z hz n => ?_⟩
  calc
    ‖qp r z n‖ ≤ ∏ i ∈ range n, ‖1 - z * r ^ i‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ i ∈ range n, Real.exp (R * ‖r‖ ^ i) := by
      apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
      intro i _
      calc
        ‖1 - z * r ^ i‖ ≤ 1 + ‖z‖ * ‖r‖ ^ i := by
          simpa only [norm_one, norm_mul, norm_pow] using norm_sub_le (1 : ℂ) (z * r ^ i)
        _ ≤ 1 + R * ‖r‖ ^ i :=
          add_le_add_right (mul_le_mul_of_nonneg_right hz (pow_nonneg (norm_nonneg r) i)) 1
        _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (R * ‖r‖ ^ i)
    _ ≤ M := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr ((geom r hr R).sum_le_tsum _
        (fun i _ => mul_nonneg hR (pow_nonneg (norm_nonneg _) _)))

private theorem qp_dist (r z : ℂ) (M : ℝ) (h : ∀ n, ‖qp r z n‖ ≤ M) (n : ℕ) :
    dist (qp r z n) (qp r z (n+1)) ≤ M * ‖z‖ * ‖r‖ ^ n := by
  rw [dist_eq_norm, qp_last,
    show qp r z n - qp r z n * (1 - z * r ^ n) = qp r z n * z * r ^ n by ring,
    norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))
    (pow_nonneg (norm_nonneg _) _)

private theorem qp_limit (r z : ℂ) (hr : ‖r‖ < 1) :
    Tendsto (qp r z) atTop (𝓝 (pp r z)) := by
  obtain ⟨M, _, hM⟩ := finite_product_bound r hr ‖z‖ (norm_nonneg _)
  exact (cauchySeq_of_dist_le_of_summable _ (qp_dist r z M (hM z le_rfl))
    (geom r hr (M * ‖z‖))).tendsto_limUnder

private theorem pp_first (r z : ℂ) (hr : ‖r‖ < 1) :
    pp r z = (1 - z) * pp r (z * r) := by
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  exact tendsto_nhds_unique ((qp_limit r z hr).comp hshift)
    (((qp_limit r (z * r) hr).const_mul (1 - z)).congr (fun n => (qp_first r z n).symm))

private theorem qp_pp (r z : ℂ) (hr : ‖r‖ < 1) (n : ℕ) :
    pp r z = qp r z n * pp r (z * r ^ n) := by
  induction n with
  | zero => simp [qp_zero]
  | succ n ih =>
    conv_lhs => rw [ih]
    rw [pp_first r (z * r ^ n) hr, qp_last, pow_succ, mul_assoc, mul_assoc]

private theorem pp_limit_one {ι : Type*} {l : Filter ι} {z : ι → ℂ}
    (r : ℂ) (hr : ‖r‖ < 1) (hz : Tendsto z l (𝓝 0)) :
    Tendsto (fun i => pp r (z i)) l (𝓝 1) := by
  obtain ⟨M, hMpos, hM⟩ := finite_product_bound r hr 1 zero_le_one
  let C := ∑' n : ℕ, ‖r‖ ^ n
  have hsmall : ∀ᶠ i in l, ‖z i‖ < 1 :=
    hz.norm.eventually (gt_mem_nhds (by norm_num))
  have hbound (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖pp r w - 1‖ ≤ M * ‖w‖ * C := by
    apply le_of_tendsto ((qp_limit r w hr).sub_const 1).norm
    refine Eventually.of_forall fun n => ?_
    have hd := dist_le_range_sum_of_dist_le (f := qp r w) (d := fun i => M * ‖w‖ * ‖r‖ ^ i) n
      (fun {k} _ => qp_dist r w M (hM w hw) k)
    rw [qp_zero, dist_comm, dist_eq_norm] at hd
    exact hd.trans (by
      rw [← tsum_mul_left]
      exact (geom r hr (M * ‖w‖)).sum_le_tsum _ (fun i _ => by positivity))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
    (hsmall.mono fun i hi => hbound _ hi.le) ?_
  simpa only [norm_zero, mul_zero, zero_mul] using (hz.norm.const_mul M).mul_const C

private theorem pp_ne (r z : ℂ) (hr : ‖r‖ < 1)
    (hz : ∀ n : ℕ, z * r ^ n ≠ 1) : pp r z ≠ 0 := by
  have hs : Tendsto (fun n : ℕ => z * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).const_mul z
  have hp := pp_limit_one r hr hs
  have he : ∀ᶠ n : ℕ in atTop, pp r (z * r ^ n) ≠ 0 :=
    hp.eventually (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨n, hn⟩ := he.exists
  rw [qp_pp r z hr n]
  apply mul_ne_zero _ hn
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (Ne.symm (hz i)))

private theorem pp_ne_of_norm (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ < 1) :
    pp r z ≠ 0 := by
  apply pp_ne r z hr
  intro n hn
  have hpow : ‖r‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hr.le
  have : ‖z * r ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) hpow).trans_lt hz
  rw [hn, norm_one] at this
  exact (lt_irrefl _ this)

private theorem Q_ne (r : ℂ) (hr : ‖r‖ < 1) (n : ℕ) : qp r r n ≠ 0 :=
  left_ne_zero_of_mul (qp_pp r r hr n ▸ pp_ne_of_norm r r hr hr)

private theorem product_bound (r : ℂ) (hr : ‖r‖ < 1) (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, ‖z‖ ≤ R →
      (∀ n, ‖qp r z n‖ ≤ M) ∧ ‖pp r z‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := finite_product_bound r hr R hR
  exact ⟨M, hM, fun z hz => ⟨h z hz, le_of_tendsto (qp_limit r z hr).norm
    (Eventually.of_forall (h z hz))⟩⟩

private theorem Q_inv_bound (r : ℂ) (hr : ‖r‖ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ‖(qp r r n)⁻¹‖ ≤ M := by
  have h := Metric.isBounded_range_of_tendsto _ ((qp_limit r r hr).inv₀ (pp_ne_of_norm r r hr hr))
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp h
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n => ?_⟩
  apply le_trans _ (le_max_left M 1)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hM (Set.mem_range_self n)

private def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + n

private theorem tri_add (m n : ℕ) : tri (m + n) = tri m + tri n + m * n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [Nat.add_succ]
    change tri (m + n) + (m + n) = tri m + (tri n + n) + m * (n + 1)
    rw [ih, Nat.mul_succ]
    omega

private theorem tri_mul_two (n : ℕ) : n * n = 2 * tri n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tri, Nat.succ_mul, Nat.mul_succ] at *
    omega

private theorem tri_even (n : ℕ) : tri (2 * n) = 4 * tri n + n := by
  rw [two_mul, tri_add, tri_mul_two]
  omega

private theorem tri_odd (n : ℕ) : tri (2 * n + 1) = 4 * tri n + 3 * n := by
  simp only [tri, tri_even]
  omega

private theorem summable_geom_dom {f : ℕ → ℂ} {ρ C : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hf : ∀ n, ‖f n‖ ≤ C * ρ ^ n) :
    Summable f :=
  ((summable_geometric_of_lt_one hρ hρ').mul_left C).of_norm_bounded hf

private theorem weighted_norm_summable (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1)
    {f : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) :
    Summable (fun n => ‖r ^ tri n * z ^ n * f n‖) := by
  rw [← summable_nat_add_iff 1]
  apply (geom r hr M).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  have hM₀ := (norm_nonneg _).trans (hM (n + 1))
  simp only [norm_mul, norm_pow]
  have ht : ‖r‖ ^ tri (n + 1) ≤ ‖r‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg _) hr.le (by simp only [tri]; omega)
  calc
    _ ≤ ‖r‖ ^ n * 1 * M := mul_le_mul
      (mul_le_mul ht (pow_le_one₀ (norm_nonneg _) hz) (by positivity) (by positivity))
      (hM _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem weighted_summable (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1)
    {f : ℕ → ℂ} {M : ℝ} (hM : ∀ n, ‖f n‖ ≤ M) :
    Summable (fun n => r ^ tri n * z ^ n * f n) :=
  .of_norm (weighted_norm_summable r z hr hz hM)

/- Euler’s product expansion. -/

private def eTerm (r z : ℂ) (n : ℕ) : ℂ :=
  r ^ tri n * z ^ n / qp r r n

private def eSum (r z : ℂ) : ℂ := ∑' n, eTerm r z n

private theorem eTerm_norm_summable (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) :
    Summable (fun n => ‖eTerm r z n‖) := by
  obtain ⟨M, _, hM⟩ := Q_inv_bound r hr
  unfold eTerm
  simp only [div_eq_mul_inv]
  exact weighted_norm_summable r z hr hz hM

private theorem eTerm_summable (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) :
    Summable (eTerm r z) :=
  .of_norm (eTerm_norm_summable r z hr hz)

private theorem eTerm_sub (r z : ℂ) (hr : ‖r‖ < 1) (n : ℕ) :
    eTerm r z (n + 1) - eTerm r (z * r) (n + 1) = z * eTerm r (z * r) n := by
  have hn : 1 - r * r ^ n ≠ 0 := by
    have h := Q_ne r hr (n + 1)
    rw [qp_last] at h
    exact right_ne_zero_of_mul h
  simp only [eTerm, tri, qp_last, pow_add, mul_pow, pow_succ z]
  have hn' : 1 - r ^ n * r ≠ 0 := by simpa only [mul_comm] using hn
  field_simp [Q_ne r hr n, hn, hn']

private theorem eSum_step (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) :
    eSum r z = (1 + z) * eSum r (z * r) := by
  have hz' : ‖z * r‖ ≤ 1 := by rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg r]
  have h := eTerm_summable r z hr hz
  have h' := eTerm_summable r (z * r) hr hz'
  have hdiff : eSum r z - eSum r (z * r) = z * eSum r (z * r) := by
    unfold eSum
    rw [← h.tsum_sub h', (h.sub h').tsum_eq_zero_add]
    change eTerm r z 0 - eTerm r (z * r) 0 + (∑' n, _) = _
    have he (w : ℂ) : eTerm r w 0 = 1 := by simp [eTerm, tri, qp_zero]
    simp only [he, sub_self, zero_add, eTerm_sub r z hr]
    rw [tsum_mul_left]
  linear_combination hdiff

private theorem eSum_limit {z : ℕ → ℂ} (r : ℂ) (hr : ‖r‖ < 1)
    (hz : Tendsto z atTop (𝓝 0)) (hb : ∀ k, ‖z k‖ ≤ 1) :
    Tendsto (fun k => eSum r (z k)) atTop (𝓝 1) := by
  obtain ⟨M, hM, hi⟩ := Q_inv_bound r hr
  have hd (n : ℕ) : Tendsto (fun k => eTerm r (z k) n) atTop (𝓝 (eTerm r 0 n)) :=
    ((tendsto_const_nhds.mul (hz.pow n)).div_const _)
  have hsum : Summable (fun n => M * ‖r‖ ^ tri n) := by
    rw [← summable_nat_add_iff 1]
    refine (geom r hr M).of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) hr.le (by simp only [tri]; omega)) hM.le
  have h :=
    tendsto_tsum_of_dominated_convergence hsum hd (Eventually.of_forall fun k n => by
      rw [eTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_pow]
      calc
        _ ≤ ‖r‖ ^ tri n * 1 * M := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hb k)) (by positivity))
          (hi n) (norm_nonneg _) (by positivity)
        _ = _ := by ring)
  have hzero : (∑' n, eTerm r 0 n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [eTerm, tri, qp_zero]
    intro n hn
    simp [eTerm, zero_pow hn]
  rwa [hzero] at h

private theorem eSum_eq_pp (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) :
    eSum r z = pp r (-z) := by
  have hz' (n : ℕ) : ‖z * r ^ n‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ hz (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hr.le)
  have hterm (n : ℕ) : eSum r z = qp r (-z) n * eSum r (z * r ^ n) := by
    induction n with
    | zero => simp [qp_zero]
    | succ n ih =>
      conv_lhs => rw [ih, eSum_step r (z * r ^ n) hr (hz' n)]
      rw [qp_last, pow_succ, mul_assoc]
      ring
  have hlim := (qp_limit r (-z) hr).mul
    (eSum_limit r hr ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).const_mul z |>.trans
      (by simp : 𝓝 (z * 0) ≤ 𝓝 0)) hz')
  have hc : Tendsto (fun _ : ℕ => eSum r z) atTop (𝓝 (pp r (-z))) := by
    simpa only [mul_one] using hlim.congr (fun n => (hterm n).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hc


/- The $q$-binomial expansion with upper parameter $-1$. -/

private def bTerm (r z : ℂ) (n : ℕ) : ℂ :=
  qp r (-1) n * z ^ n / qp r r n

private def bSum (r z : ℂ) : ℂ := ∑' n, bTerm r z n

private theorem bTerm_bound (r : ℂ) (hr : ‖r‖ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ (z : ℂ) (n : ℕ), ‖bTerm r z n‖ ≤ M * ‖z‖ ^ n := by
  obtain ⟨C, hC, hC'⟩ := product_bound r hr 1 zero_le_one
  obtain ⟨D, hD, hD'⟩ := Q_inv_bound r hr
  have hc := (hC' (-1) (by simp)).1
  refine ⟨C * D, mul_pos hC hD, fun z n => ?_⟩
  simp only [bTerm, div_eq_mul_inv, norm_mul, norm_pow]
  calc
    _ ≤ C * ‖z‖ ^ n * D :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hc n) (by positivity)) (hD' n)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem bTerm_summable (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ < 1) :
    Summable (bTerm r z) := by
  obtain ⟨M, _, hM⟩ := bTerm_bound r hr
  exact summable_geom_dom (norm_nonneg z) hz (hM z)

private theorem bTerm_sub (r z : ℂ) (hr : ‖r‖ < 1) (n : ℕ) :
    bTerm r z (n + 1) - bTerm r (z * r) (n + 1) =
      z * (bTerm r z n + bTerm r (z * r) n) := by
  have hn : 1 - r * r ^ n ≠ 0 := by
    have h := Q_ne r hr (n + 1)
    rw [qp_last] at h
    exact right_ne_zero_of_mul h
  simp only [bTerm, qp_last, mul_pow, pow_succ z, pow_succ r]
  have hn' : 1 - r ^ n * r ≠ 0 := by simpa only [mul_comm] using hn
  field_simp [Q_ne r hr n, hn, hn']
  ring

private theorem bSum_step (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * bSum r z = (1 + z) * bSum r (z * r) := by
  have hz' : ‖z * r‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hr.le).trans_lt hz
  have h := bTerm_summable r z hr hz
  have h' := bTerm_summable r (z * r) hr hz'
  have hdiff : bSum r z - bSum r (z * r) = z * (bSum r z + bSum r (z * r)) := by
    unfold bSum
    rw [← h.tsum_sub h', (h.sub h').tsum_eq_zero_add]
    change bTerm r z 0 - bTerm r (z * r) 0 + (∑' n, _) = _
    have hb (w : ℂ) : bTerm r w 0 = 1 := by simp [bTerm, qp_zero]
    simp only [hb, sub_self, zero_add, bTerm_sub r z hr]
    rw [tsum_mul_left, h.tsum_add h']
  linear_combination hdiff

private theorem bSum_limit {z : ℕ → ℂ} (r : ℂ) (hr : ‖r‖ < 1)
    (hz : Tendsto z atTop (𝓝 0)) : Tendsto (fun k => bSum r (z k)) atTop (𝓝 1) := by
  obtain ⟨M, hM, hi⟩ := bTerm_bound r hr
  have hsmall : ∀ᶠ k in atTop, ‖z k‖ < 1 / 2 :=
    hz.norm.eventually (gt_mem_nhds (by norm_num))
  have hd (n : ℕ) : Tendsto (fun k => bTerm r (z k) n) atTop (𝓝 (bTerm r 0 n)) :=
    ((tendsto_const_nhds.mul (hz.pow n)).div_const _)
  have h :=
    tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1) |>.mul_left M)
      hd (hsmall.mono fun k hk n => (hi (z k) n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hk.le _) hM.le))
  have hzero : (∑' n, bTerm r 0 n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [bTerm, qp_zero]
    intro n hn
    simp [bTerm, zero_pow hn]
  rwa [hzero] at h

private theorem bSum_eq_pp (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ < 1) :
    bSum r z * pp r z = pp r (-z) := by
  have hz' (n : ℕ) : ‖z * r ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hr.le)).trans_lt hz
  let F (w : ℂ) := bSum r w * pp r w
  have hstep (w : ℂ) (hw : ‖w‖ < 1) : F w = (1 + w) * F (w * r) := by
    dsimp [F]
    rw [pp_first r w hr, ← mul_assoc, mul_comm (bSum r w), bSum_step r w hr hw, mul_assoc]
  have hterm (n : ℕ) : F z = qp r (-z) n * F (z * r ^ n) := by
    induction n with
    | zero => simp [qp_zero]
    | succ n ih =>
      conv_lhs => rw [ih, hstep _ (hz' n)]
      rw [qp_last, pow_succ, mul_assoc]
      ring
  have harg : Tendsto (fun n : ℕ => z * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).const_mul z
  have hf : Tendsto (fun n : ℕ => F (z * r ^ n)) atTop (𝓝 1) := by
    simpa only [mul_one] using (bSum_limit r hr harg).mul (pp_limit_one r hr harg)
  have hc : Tendsto (fun _ : ℕ => F z) atTop (𝓝 (pp r (-z))) := by
    simpa only [mul_one] using ((qp_limit r (-z) hr).mul hf).congr (fun n => (hterm n).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hc


private def move (a b : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (b * v.1 + a * v.2, v.1)

private theorem move_norm (a b : ℂ) (v w : ℂ × ℂ) (B : ℝ)
    (hB : ‖b‖ + ‖a‖ ≤ B) (hB' : 1 ≤ B) :
    ‖move a b v - move a b w‖ ≤ B * ‖v - w‖ := by
  have h1 : ‖v.1 - w.1‖ ≤ ‖v - w‖ := le_max_left _ _
  have h2 : ‖v.2 - w.2‖ ≤ ‖v - w‖ := le_max_right _ _
  rw [Prod.norm_def]
  change max ‖b * v.1 + a * v.2 - (b * w.1 + a * w.2)‖ ‖v.1 - w.1‖ ≤ _
  apply max_le
  · rw [show b * v.1 + a * v.2 - (b * w.1 + a * w.2) =
        b * (v.1 - w.1) + a * (v.2 - w.2) by ring]
    calc
      _ ≤ ‖b‖ * ‖v.1 - w.1‖ + ‖a‖ * ‖v.2 - w.2‖ := by
        simpa only [norm_mul] using norm_add_le (b * (v.1 - w.1)) (a * (v.2 - w.2))
      _ ≤ ‖b‖ * ‖v - w‖ + ‖a‖ * ‖v - w‖ := add_le_add
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg b))
        (mul_le_mul_of_nonneg_left h2 (norm_nonneg a))
      _ = (‖b‖ + ‖a‖) * ‖v - w‖ := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  · exact h1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB' (norm_nonneg (v-w)))

private def scaled (L : ℂ) (v : ℂ × ℂ) : ℂ × ℂ := (L * v.1, L * v.2)

private theorem scaled_move (L a b : ℂ) (v : ℂ × ℂ) :
    scaled L (move a b v) = move a b (scaled L v) := by
  apply Prod.ext
  · change L * (b * v.1 + a * v.2) = b * (L * v.1) + a * (L * v.2)
    ring
  · rfl

private theorem cont_step (a b : ℕ → ℂ) (k n : ℕ) :
    continuants a b k (n + 1) = move (a k) (b k) (continuants a b (k + 1) n) := by
  rw [continuants.eq_2]
  cases (continuants a b (k + 1) n)
  rfl

private theorem cont_error (a b f : ℕ → ℂ) (L : ℂ) (B m : ℕ → ℝ)
    (hB : ∀ k, ‖b k‖ + ‖a k‖ ≤ B k) (hB' : ∀ k, 1 ≤ B k)
    (hm : ∀ k, 1 ≤ m k) (hmstep : ∀ k, B k * m (k + 1) ≤ m k)
    (hrec : ∀ k, f k = b k * f (k + 1) + a k * f (k + 2))
    (k n : ℕ) :
    ‖scaled L (continuants a b k n) - (f k, f (k + 1))‖ ≤
      m k * ‖scaled L (b (k + n), 1) - (f (k + n), f (k + n + 1))‖ := by
  induction n generalizing k with
  | zero =>
    simp only [continuants.eq_1, Nat.add_zero]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hm k)
      (norm_nonneg (scaled L (b k, 1) - (f k, f (k + 1))))
  | succ n ih =>
    have hh : (f k, f (k + 1)) = move (a k) (b k) (f (k + 1), f (k + 2)) :=
      Prod.ext (hrec k) rfl
    rw [cont_step, scaled_move, hh]
    let err := ‖scaled L (b (k + (n + 1)), 1) - (f (k + (n + 1)), f (k + (n + 1) + 1))‖
    have he := ih (k + 1)
    rw [show k + 1 + n = k + (n + 1) by omega] at he
    calc
      _ ≤ B k * ‖scaled L (continuants a b (k + 1) n) - (f (k + 1), f (k + 2))‖ :=
        move_norm _ _ _ _ _ (hB k) (hB' k)
      _ ≤ B k * (m (k + 1) * err) :=
        mul_le_mul_of_nonneg_left he ((zero_le_one : (0 : ℝ) ≤ 1).trans (hB' k))
      _ ≤ m k * err := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hmstep k) (norm_nonneg _)

private theorem exp_step (C ρ : ℝ) (hρ : ρ < 1) (k : ℕ) :
    (1 + C * ρ ^ k) * Real.exp (C / (1 - ρ) * ρ ^ (k + 1)) ≤
      Real.exp (C / (1 - ρ) * ρ ^ k) := by
  calc
    _ ≤ Real.exp (C * ρ ^ k) * Real.exp (C / (1 - ρ) * ρ ^ (k + 1)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [add_comm] using Real.add_one_le_exp (C * ρ ^ k)
    _ = _ := by
      rw [← Real.exp_add, pow_succ]
      congr 1
      field_simp [show (1 - ρ) ≠ 0 by linarith]
      ring

/-- A solution of the backward continuant recurrence determines the limit when
the endpoint values tend to the same constant. -/
private theorem continuant_value (a b f : ℕ → ℂ) (c L : ℂ)
    (ρ C : ℝ) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hC : 0 ≤ C)
    (hb : Tendsto b atTop (𝓝 1)) (hf : Tendsto f atTop (𝓝 L))
    (h0 : f 0 ≠ 0)
    (hbound : ∀ k, ‖b k‖ + ‖a k‖ ≤ 1 + C * ρ ^ k)
    (hrec : ∀ k, f k = b k * f (k + 1) + a k * f (k + 2)) :
    HasContinuedFractionValue c a b (c * f 1 / f 0) := by
  let m (k : ℕ) := Real.exp (C / (1 - ρ) * ρ ^ k)
  have hm (k : ℕ) : 1 ≤ m k :=
    Real.one_le_exp (mul_nonneg (div_nonneg hC (by linarith)) (pow_nonneg hρ _))
  have hB (k : ℕ) : 1 ≤ 1 + C * ρ ^ k :=
    le_add_of_nonneg_right (mul_nonneg hC (pow_nonneg hρ _))
  have herr := cont_error a b f L _ m hbound hB hm (exp_step C ρ hρ') hrec
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hb' : Tendsto (fun k => scaled L (b k, 1)) atTop (𝓝 (L, L)) := by
    simpa only [scaled, mul_one] using (hb.const_mul L).prodMk_nhds tendsto_const_nhds
  have herr₀ : Tendsto (fun k => ‖scaled L (b k, 1) - (f k, f (k + 1))‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero] using (hb'.sub (hf.prodMk_nhds (hf.comp hshift))).norm
  have hlimit : Tendsto (fun n => scaled L (continuants a b 0 n)) atTop (𝓝 (f 0, f 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero_norm _ (by simpa only [mul_zero] using herr₀.const_mul (m 0))
    intro n
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simpa only [Nat.zero_add] using herr 0 n
  have hp : Tendsto (fun n => L * (continuants a b 0 n).1) atTop (𝓝 (f 0)) :=
    (continuous_fst.tendsto _).comp hlimit
  have hd : Tendsto (fun n => L * (continuants a b 0 n).2) atTop (𝓝 (f 1)) :=
    (continuous_snd.tendsto _).comp hlimit
  have hL : L ≠ 0 := by
    intro he
    have hp0 : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (f 0)) := by
      simpa only [he, zero_mul] using hp
    exact h0 (tendsto_nhds_unique hp0 tendsto_const_nhds)
  have he : ∀ᶠ n in atTop, L * (continuants a b 0 n).1 ≠ 0 :=
    hp.eventually (isOpen_ne.mem_nhds h0)
  refine ⟨he.mono fun n hn => right_ne_zero_of_mul hn, ?_⟩
  exact ((hd.const_mul c).div hp h0).congr (fun n => by
    change c * (L * (continuants a b 0 n).2) / (L * (continuants a b 0 n).1) = _
    rw [mul_comm L (continuants a b 0 n).1, mul_left_comm c L, mul_comm L (c * _)]
    exact mul_div_mul_right _ _ hL)

private theorem pp_plus_ne (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ < 1) :
    pp r (-z) ≠ 0 := pp_ne_of_norm r (-z) hr (by simpa only [norm_neg] using hz)

private theorem pp_at_one (r : ℂ) (hr : ‖r‖ < 1) :
    pp r (-1) = 2 * pp r (-r) := by
  rw [pp_first r (-1) hr]
  ring_nf

private theorem pp_pair (r z : ℂ) (hr : ‖r‖ < 1) :
    pp r z * pp r (-z) = pp (r ^ 2) (z ^ 2) := by
  have hr2 : ‖r ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  have h := ((qp_limit r z hr).mul (qp_limit r (-z) hr)).congr (fun n => qp_pair r z n)
  exact tendsto_nhds_unique h (qp_limit _ _ hr2)


/- The backward recurrence for Ramanujan’s octic fraction. -/

private def gTerm (x : ℂ) (k n : ℕ) : ℂ :=
  x ^ (n * n + k * n) * pp x (-(x ^ (k + n))) / qp x x n

private def gSum (x : ℂ) (k : ℕ) : ℂ := ∑' n, gTerm x k n

private theorem pow_lt (q : ℂ) (hq : ‖q‖ < 1) {n : ℕ} (hn : 0 < n) :
    ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hn.ne'

private theorem pow_norm_le (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : ‖q ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hq.le

private theorem gTerm_bound (x : ℂ) (hx : ‖x‖ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ k n : ℕ, ‖gTerm x k n‖ ≤ M * ‖x‖ ^ n := by
  obtain ⟨C, hC, hc⟩ := product_bound x hx 1 zero_le_one
  obtain ⟨D, hD, hd⟩ := Q_inv_bound x hx
  refine ⟨C * D, mul_pos hC hD, fun k n => ?_⟩
  have hpow : ‖x‖ ^ (n * n + k * n) ≤ ‖x‖ ^ n := by
    apply pow_le_pow_of_le_one (norm_nonneg _) hx.le
    cases n with
    | zero => simp
    | succ n => exact (Nat.le_mul_of_pos_left (n + 1) (Nat.succ_pos n)).trans (Nat.le_add_right _ _)
  simp only [gTerm, div_eq_mul_inv, norm_mul, norm_pow]
  calc
    _ ≤ ‖x‖ ^ n * C * D := by
      apply mul_le_mul _ (hd n) (norm_nonneg _) (by positivity)
      exact mul_le_mul hpow ((hc _ (by simpa using pow_norm_le x hx (k + n))).2)
        (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by ring

private theorem gTerm_summable (x : ℂ) (hx : ‖x‖ < 1) (k : ℕ) : Summable (gTerm x k) := by
  obtain ⟨M, _, hM⟩ := gTerm_bound x hx
  exact summable_geom_dom (norm_nonneg _) hx (hM k)

private theorem pp_pow_step (x : ℂ) (hx : ‖x‖ < 1) (n : ℕ) :
    pp x (-(x ^ n)) = (1 + x ^ n) * pp x (-(x ^ (n + 1))) := by
  rw [pp_first x (-(x ^ n)) hx]
  simp only [sub_neg_eq_add, neg_mul, pow_succ]

private theorem gTerm_diff (x : ℂ) (hx : ‖x‖ < 1) (k n : ℕ) :
    gTerm x k n - (1 + x ^ k) * gTerm x (k + 1) n =
      (1 - x ^ n) * x ^ (n * n + k * n) * pp x (-(x ^ (k + 1 + n))) / qp x x n := by
  simp only [gTerm]
  rw [pp_pow_step x hx (k + n), show k + n + 1 = k + 1 + n by omega,
    show n * n + (k + 1) * n = n * n + k * n + n by ring, pow_add x (n * n + k * n) n,
    pow_add x k n]
  ring

private theorem gSum_step (x : ℂ) (hx : ‖x‖ < 1) (k : ℕ) :
    gSum x k = (1 + x ^ k) * gSum x (k + 1) + x ^ (k + 1) * gSum x (k + 2) := by
  have hs := gTerm_summable x hx k
  have hs' := (gTerm_summable x hx (k + 1)).mul_left (1 + x ^ k)
  have hdiff : gSum x k - (1 + x ^ k) * gSum x (k + 1) = x ^ (k + 1) * gSum x (k + 2) := by
    unfold gSum
    rw [← tsum_mul_left, ← hs.tsum_sub hs', (hs.sub hs').tsum_eq_zero_add]
    change gTerm x k 0 - (1 + x ^ k) * gTerm x (k + 1) 0 + (∑' n, _) = _
    simp only [gTerm_diff x hx, pow_zero, sub_self, zero_mul, zero_div, zero_add]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [gTerm, qp_last, show k + 1 + (n + 1) = k + 2 + n by omega,
      show (n + 1) * (n + 1) + k * (n + 1) = n * n + (k + 2) * n + (k + 1) by ring,
      pow_add x _ (k + 1), ← pow_succ']
    have hn : 1 - x ^ (n + 1) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have hh := pow_lt x hx (Nat.succ_pos n)
      rw [← he, norm_one] at hh
      exact lt_irrefl _ hh
    field_simp [hn, Q_ne x hx n]
  linear_combination hdiff

private theorem gSum_limit (x : ℂ) (hx : ‖x‖ < 1) :
    Tendsto (gSum x) atTop (𝓝 1) := by
  obtain ⟨M, _, hM⟩ := gTerm_bound x hx
  have ht (n : ℕ) : Tendsto (fun k => gTerm x k n) atTop (𝓝 (if n = 0 then 1 else 0)) := by
    have hpow : Tendsto (fun k : ℕ => -(x ^ (k + n))) atTop (𝓝 0) := by
      simpa only [neg_zero, Function.comp_def] using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).comp (tendsto_add_atTop_nat n)).neg
    have hpp := pp_limit_one x hx hpow
    by_cases hn : n = 0
    · subst n
      simpa [gTerm, qp_zero] using hpp
    · have hnn := pow_lt x hx (Nat.pos_of_ne_zero hn)
      have hterm : Tendsto (fun k : ℕ => x ^ (n * n + k * n)) atTop (𝓝 0) := by
        simpa only [pow_add, pow_mul, Nat.mul_comm _ n, mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnn).const_mul (x ^ (n * n))
      simpa only [gTerm, if_neg hn, zero_mul, zero_div] using
        (hterm.mul hpp).div_const (qp x x n)
  have hh := tendsto_tsum_of_dominated_convergence (geom x hx M) ht (Eventually.of_forall hM)
  have hsum : (∑' n : ℕ, if n = 0 then (1 : ℂ) else 0) = 1 := tsum_ite_eq 0 1
  change Tendsto (fun k : ℕ => ∑' n, gTerm x k n) atTop (𝓝 1)
  simpa only [hsum] using hh

private theorem gTerm_closed (x : ℂ) (hx : ‖x‖ < 1) (k n : ℕ) :
    x ^ (n * n + k * n) * pp x (-(x ^ (1 + n))) / qp x x n =
      pp x (-x) * eTerm (x ^ 2) (x ^ (k + 1)) n := by
  have he := qp_pp x (-x) hx n
  rw [neg_mul, ← pow_succ'] at he
  have hp : qp x (-x) n ≠ 0 := left_ne_zero_of_mul (he ▸ pp_plus_ne x x hx hx)
  rw [eTerm, ← qp_pair, he, ← pow_mul, ← pow_mul, ← pow_add]
  have hh : 2 * tri n + (k + 1) * n = n * n + k * n := by
    rw [tri_mul_two, Nat.add_mul]
    omega
  rw [hh, Nat.add_comm n 1]
  field_simp [Q_ne x hx n, hp]

private theorem gSum_one (x : ℂ) (hx : ‖x‖ < 1) :
    gSum x 1 = pp x (-x) * pp (x ^ 2) (-(x ^ 2)) := by
  unfold gSum
  rw [← eSum_eq_pp (x ^ 2) (x ^ 2) (pow_lt x hx (by decide)) (pow_norm_le x hx _)]
  rw [eSum, ← tsum_mul_left]
  exact tsum_congr (fun n => gTerm_closed x hx 1 n)

private theorem gSum_zero_sub_one (x : ℂ) (hx : ‖x‖ < 1) :
    gSum x 0 - gSum x 1 = pp x (-x) * pp (x ^ 2) (-x) := by
  unfold gSum
  rw [← (gTerm_summable x hx 0).tsum_sub (gTerm_summable x hx 1)]
  rw [← eSum_eq_pp (x ^ 2) x (pow_lt x hx (by decide)) hx.le, eSum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hc := gTerm_closed x hx 0 n
  rw [pow_one] at hc
  rw [← hc]
  simp only [gTerm, Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
  rw [pp_pow_step x hx n, Nat.add_comm 1 n, pow_add]
  ring

private theorem octic_value (x c : ℂ) (hx : ‖x‖ < 1) :
    HasContinuedFractionValue c (fun k => x ^ (k + 1))
      (fun k => if k = 0 then 1 else 1 + x ^ k)
      (c * (pp (x ^ 2) (-(x ^ 2)) / pp (x ^ 2) (-x))) := by
  let f (k : ℕ) := if k = 0 then gSum x 0 - gSum x 1 else gSum x k
  have h0 : f 0 = pp x (-x) * pp (x ^ 2) (-x) := by
    simpa only [f, if_pos rfl] using gSum_zero_sub_one x hx
  have h1 : f 1 = pp x (-x) * pp (x ^ 2) (-(x ^ 2)) := by
    simpa only [f, Nat.one_ne_zero, if_false] using gSum_one x hx
  have hpp := pp_plus_ne (x ^ 2) x (pow_lt x hx (by decide)) hx
  have hpx := pp_plus_ne x x hx hx
  have hval : c * f 1 / f 0 = c * (pp (x ^ 2) (-(x ^ 2)) / pp (x ^ 2) (-x)) := by
    rw [h0, h1]
    field_simp [hpx, hpp]
  rw [← hval]
  refine continuant_value _ _ f c 1 ‖x‖ 2 (norm_nonneg _) hx (by norm_num)
    ?_ ?_ (h0 ▸ mul_ne_zero hpx hpp) ?_ ?_
  · have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
    have h : Tendsto (fun k : ℕ => 1 + x ^ k) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add hp
    exact h.congr' (eventually_atTop.mpr ⟨1, fun k hk => by simp [show k ≠ 0 by omega]⟩)
  · exact (gSum_limit x hx).congr'
      (eventually_atTop.mpr ⟨1, fun k hk => by simp [f, show k ≠ 0 by omega]⟩)
  · intro k
    have ha : ‖x ^ (k + 1)‖ ≤ ‖x‖ ^ k := by
      rw [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega)
    have hb : ‖if k = 0 then (1 : ℂ) else 1 + x ^ k‖ ≤ 1 + ‖x‖ ^ k := by
      split
      · simp_all
      · simpa only [norm_one, norm_pow] using norm_add_le (1 : ℂ) (x ^ k)
    linarith
  · intro k
    cases k with
    | zero =>
      change gSum x 0 - gSum x 1 = 1 * gSum x 1 + x ^ 1 * gSum x 2
      have h := gSum_step x hx 0
      simp only [Nat.zero_add, pow_zero, pow_one] at h
      rw [pow_one]
      linear_combination h
    | succ k =>
      simpa [f, Nat.succ_ne_zero] using gSum_step x hx (k + 1)


/- The backward recurrence for the proposed fraction. -/

private def hTerm (r z a b c : ℂ) (n : ℕ) : ℂ :=
  qp r a n * qp r b n * pp r (c * r ^ n) * z ^ n / qp r r n

private def hSum (r z a b c : ℂ) : ℂ := ∑' n, hTerm r z a b c n

private theorem hTerm_bound (r : ℂ) (hr : ‖r‖ < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ z a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      ∀ n : ℕ, ‖hTerm r z a b c n‖ ≤ M * ‖z‖ ^ n := by
  obtain ⟨C, hC, hc⟩ := product_bound r hr 1 zero_le_one
  obtain ⟨D, hD, hd⟩ := Q_inv_bound r hr
  refine ⟨C ^ 3 * D, by positivity, fun z a b c ha hb hc' n => ?_⟩
  have ht : ‖c * r ^ n‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hc' (norm_nonneg _) (pow_norm_le r hr n)
  simp only [hTerm, div_eq_mul_inv, norm_mul, norm_pow]
  calc
    _ ≤ C * C * C * ‖z‖ ^ n * D := by
      apply mul_le_mul _ (hd n) (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul _ (hc _ ht).2 (by positivity) (by positivity)
      exact mul_le_mul ((hc _ ha).1 _) ((hc _ hb).1 _) (by positivity) hC.le
    _ = _ := by ring

private theorem hTerm_summable (r z a b c : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ < 1)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    Summable (hTerm r z a b c) := by
  obtain ⟨M, _, hM⟩ := hTerm_bound r hr
  exact summable_geom_dom (norm_nonneg _) hz (hM _ _ _ _ ha hb hc)

private theorem hTerm_step (r z a b c : ℂ) (hr : ‖r‖ < 1) (n : ℕ) :
    hTerm r z a b c (n + 1) - (1 - c) * hTerm r z a (b * r) (c * r) (n + 1) =
      ((1 - a) * (c - b) * z) * hTerm r z (a * r) (b * r) (c * r * r) n := by
  simp only [hTerm]
  rw [qp_first r a n, qp_first r b n, qp_last r (b * r) n, qp_last r r n,
    pp_first r (c * r ^ (n + 1)) hr]
  simp only [pow_succ' r, pow_succ z, mul_assoc]
  have hn : 1 - r * r ^ n ≠ 0 := by
    have h := Q_ne r hr (n + 1)
    rw [qp_last] at h
    exact right_ne_zero_of_mul h
  field_simp [Q_ne r hr n, hn]
  ring

private theorem hSum_step (r z a b c : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ < 1)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    hSum r z a b c = (1 - c) * hSum r z a (b * r) (c * r) +
      ((1 - a) * (c - b) * z) * hSum r z (a * r) (b * r) (c * r * r) := by
  have hm (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖w * r‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hw (norm_nonneg _) hr.le
  have hs := hTerm_summable r z a b c hr hz ha hb hc
  have hs' := (hTerm_summable r z a (b * r) (c * r) hr hz ha (hm b hb) (hm c hc)).mul_left (1 - c)
  have hzero : hTerm r z a b c 0 - (1 - c) * hTerm r z a (b * r) (c * r) 0 = 0 := by
    simp only [hTerm, qp_zero, pow_zero, one_mul, mul_one, div_one]
    rw [pp_first r c hr, sub_self]
  have hdiff : hSum r z a b c - (1 - c) * hSum r z a (b * r) (c * r) =
      ((1 - a) * (c - b) * z) * hSum r z (a * r) (b * r) (c * r * r) := by
    unfold hSum
    rw [← tsum_mul_left, ← hs.tsum_sub hs', (hs.sub hs').tsum_eq_zero_add]
    change hTerm r z a b c 0 - (1 - c) * hTerm r z a (b * r) (c * r) 0 + (∑' n, _) = _
    simp only [hzero, zero_add, hTerm_step r z a b c hr]
    rw [tsum_mul_left]
  linear_combination hdiff

private def H (q : ℂ) (k : ℕ) : ℂ :=
  hSum (q ^ 2) q (-(q ^ (k + 1))) (-(q ^ k)) (q ^ (2 * k + 1))

private theorem hSum_swap (r z a b c : ℂ) :
    hSum r z a b c = hSum r z b a c :=
  tsum_congr fun n => by rw [hTerm, hTerm, mul_comm (qp r a n) (qp r b n)]

private theorem H_step (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    H q k = (1 - q ^ (2 * k + 1)) * H q (k + 1) +
      q ^ (k + 1) * (1 + q ^ (k + 1)) ^ 2 * H q (k + 2) := by
  let r := q ^ 2
  let a := -(q ^ (k + 1))
  let b := -(q ^ k)
  let c := q ^ (2 * k + 1)
  have h := hSum_step r q a b c (pow_lt q hq (n := 2) (by decide)) hq
    (by simpa only [a, norm_neg] using pow_norm_le q hq (k + 1))
    (by simpa only [b, norm_neg] using pow_norm_le q hq k)
    (pow_norm_le q hq (2 * k + 1))
  have h1 : hSum r q a (b * r) (c * r) = H q (k + 1) := by
    rw [hSum_swap]
    simp only [r, a, b, c, H, neg_mul, ← pow_add]
    rw [show k + 2 = k + 1 + 1 by omega, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]
  have h2 : hSum r q (a * r) (b * r) (c * r * r) = H q (k + 2) := by
    simp only [r, a, b, c, H, neg_mul, ← pow_add]
    rw [show k + 1 + 2 = k + 2 + 1 by omega,
      show 2 * k + 1 + 2 + 2 = 2 * (k + 2) + 1 by omega]
  have ha : (1 - a) * (c - b) * q = q ^ (k + 1) * (1 + q ^ (k + 1)) ^ 2 := by
    simp only [a, b, c, sub_neg_eq_add]
    rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add q k (k + 1), pow_succ q k]
    ring
  change hSum r q a b c = _
  rw [h, h1, h2, ha]

private theorem H_limit (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (H q) atTop (𝓝 (∑' n : ℕ, q ^ n / qp (q ^ 2) (q ^ 2) n)) := by
  let r := q ^ 2
  have hr : ‖r‖ < 1 := pow_lt q hq (by decide)
  obtain ⟨M, _, hM⟩ := hTerm_bound r hr
  have hp : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have ha : Tendsto (fun k : ℕ => -(q ^ (k + 1))) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using (hp.comp (tendsto_add_atTop_nat 1)).neg
  have hb : Tendsto (fun k : ℕ => -(q ^ k)) atTop (𝓝 0) := by
    simpa only [neg_zero] using hp.neg
  have hc : Tendsto (fun k : ℕ => q ^ (2 * k + 1)) atTop (𝓝 0) := by
    simpa only [pow_add, pow_mul, pow_one, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).mul_const q
  have ht (n : ℕ) :
      Tendsto (fun k : ℕ => hTerm r q (-(q ^ (k+1))) (-(q ^ k)) (q ^ (2*k+1)) n)
        atTop (𝓝 (q ^ n / qp r r n)) := by
    have h1 := ((qp_cont r n).tendsto 0).comp ha
    have h2 := ((qp_cont r n).tendsto 0).comp hb
    have h3 := pp_limit_one r hr (by simpa only [zero_mul] using hc.mul_const (r ^ n))
    simpa only [hTerm, Function.comp_def, show qp r 0 n = 1 by simp [qp], one_mul] using
      (((h1.mul h2).mul h3).mul_const (q ^ n)).div_const (qp r r n)
  change Tendsto (fun k => ∑' n, hTerm r q (-(q ^ (k+1))) (-(q ^ k)) (q ^ (2*k+1)) n)
    atTop (𝓝 (∑' n : ℕ, q ^ n / qp r r n))
  exact tendsto_tsum_of_dominated_convergence (geom q hq M) ht
    (Eventually.of_forall fun k => hM _ _ _ _
      (by simpa only [norm_neg] using pow_norm_le q hq (k + 1))
      (by simpa only [norm_neg] using pow_norm_le q hq k)
      (pow_norm_le q hq (2 * k + 1)))


private theorem sum_even_odd {f : ℕ → ℂ} (h : Summable f) :
    (∑' n : ℕ, f (2 * n)) + (∑' n : ℕ, f (2 * n + 1)) = ∑' n, f n := by
  let e := Equiv.natSumNatEquivNat
  have he : Summable (f ∘ e) := e.summable_iff.mpr h
  have he' (n : ℕ) : e (Sum.inl n) = 2 * n := by simp [e, Equiv.natSumNatEquivNat_apply]
  have ho' (n : ℕ) : e (Sum.inr n) = 2 * n + 1 := by simp [e, Equiv.natSumNatEquivNat_apply]
  calc
    _ = ∑' i : ℕ ⊕ ℕ, (f ∘ e) i := by
      symm
      simpa only [Function.comp_def, he', ho'] using
        (he.comp_injective Sum.inl_injective).tsum_sum (he.comp_injective Sum.inr_injective)
    _ = _ := e.tsum_eq f

private theorem H_even_term (s : ℂ) (hs : ‖s‖ < 1) (n : ℕ) :
    hTerm ((s ^ 2) ^ 2) (s ^ 2) (-(s ^ 2)) (-1) (s ^ 2) n =
      pp ((s ^ 2) ^ 2) (s ^ 2) * bTerm (s ^ 2) s (2 * n) := by
  let q := s ^ 2
  let r := q ^ 2
  change hTerm r q (-q) (-1) q n = pp r q * bTerm q s (2 * n)
  have hq : ‖q‖ < 1 := pow_lt s hs (by decide)
  have hr : ‖r‖ < 1 := pow_lt q hq (by decide)
  have hqp : qp r q n ≠ 0 := left_ne_zero_of_mul (qp_pp r q hr n ▸ pp_ne_of_norm r q hr hq)
  rw [hTerm, bTerm, qp_two, qp_two, qp_pp r q hr n, pow_mul]
  simp only [neg_one_mul, ← sq]
  change qp r (-q) n * qp r (-1) n * pp r (q * r ^ n) * q ^ n / qp r r n =
    (qp r q n * pp r (q * r ^ n)) * (qp r (-1) n * qp r (-q) n * q ^ n /
      (qp r q n * qp r r n))
  field_simp [Q_ne r hr n, hqp]

private theorem H_odd_term (s : ℂ) (hs : ‖s‖ < 1) (n : ℕ) :
    2 * s * hTerm ((s ^ 2) ^ 2) (s ^ 2) (-((s ^ 2) ^ 2)) (-(s ^ 2)) ((s ^ 2) ^ 3) n =
      pp ((s ^ 2) ^ 2) (s ^ 2) * bTerm (s ^ 2) s (2 * n + 1) := by
  let q := s ^ 2
  let r := q ^ 2
  change 2 * s * hTerm r q (-r) (-q) (q ^ 3) n = pp r q * bTerm q s (2 * n + 1)
  have hq : ‖q‖ < 1 := pow_lt s hs (by decide)
  have hr : ‖r‖ < 1 := pow_lt q hq (by decide)
  have hc : ‖q ^ 3‖ < 1 := pow_lt q hq (by decide)
  have hqp : qp r (q ^ 3) n ≠ 0 :=
    left_ne_zero_of_mul (qp_pp r (q ^ 3) hr n ▸ pp_ne_of_norm r _ hr hc)
  have hn : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    rw [← he, norm_one] at hq
    exact lt_irrefl _ hq
  have hshift : q * r = q ^ 3 := by dsimp [r]; ring
  have hshift' : r * q = q ^ 3 := by dsimp [r]; ring
  rw [hTerm, bTerm, qp_first q (-1), qp_first q q, qp_two, qp_two, pp_first r q hr,
    hshift, qp_pp r (q ^ 3) hr n, pow_succ s, pow_mul]
  simp only [one_mul, sub_neg_eq_add, neg_mul, show q * q = r by exact (pow_two q).symm, hshift']
  change 2 * s * (qp r (-r) n * qp r (-q) n * pp r (q ^ 3 * r ^ n) * q ^ n / qp r r n) =
    (1 - q) * (qp r (q ^ 3) n * pp r (q ^ 3 * r ^ n)) *
      ((1 + 1) * (qp r (-q) n * qp r (-r) n) * (q ^ n * s) /
        ((1 - q) * (qp r r n * qp r (q ^ 3) n)))
  field_simp [Q_ne r hr n, hqp, hn]
  ring

private theorem H_sign (s : ℂ) (hs : ‖s‖ < 1) :
    H (s ^ 2) 0 + 2 * s * H (s ^ 2) 1 = pp (s ^ 2) (-s) ^ 2 := by
  let q := s ^ 2
  let r := q ^ 2
  have hq : ‖q‖ < 1 := pow_lt s hs (by decide)
  have hb := bTerm_summable q s hq hs
  change H q 0 + 2 * s * H q 1 = _
  have h0 : H q 0 = pp r q * ∑' n : ℕ, bTerm q s (2 * n) := by
    simp only [H, hSum, Nat.mul_zero, Nat.zero_add, pow_one, pow_zero]
    rw [← tsum_mul_left]
    exact tsum_congr (H_even_term s hs)
  have h1 : 2 * s * H q 1 = pp r q * ∑' n : ℕ, bTerm q s (2 * n + 1) := by
    simp only [H, hSum, Nat.mul_one, pow_one]
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr (H_odd_term s hs)
  rw [h0, h1, ← mul_add, sum_even_odd hb, ← bSum, ← pp_pair q s hq]
  calc
    (pp q s * pp q (-s)) * bSum q s = (bSum q s * pp q s) * pp q (-s) := by ring
    _ = _ := by rw [bSum_eq_pp q s hq hs, pow_two]


/- In the product of two Euler expansions, group the terms by the difference
of their indices. The inner sum along a diagonal is independent of that
difference. -/

private def dTerm (r : ℂ) (k n : ℕ) : ℂ :=
  r ^ (n * (n + k)) / (qp r r n * qp r r (n + k))

private def dSum (r : ℂ) (k : ℕ) : ℂ := ∑' n, dTerm r k n

private theorem dTerm_norm_summable (r : ℂ) (hr : ‖r‖ < 1) (k : ℕ) :
    Summable (fun n => ‖dTerm r k n‖) := by
  obtain ⟨M, hM, hi⟩ := Q_inv_bound r hr
  apply (geom r hr (M * M)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  have hn : n ≤ n * (n + k) := by
    cases n with
    | zero => simp
    | succ n => exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [dTerm, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow]
  calc
    _ ≤ ‖r‖ ^ n * (M * M) := by
      apply mul_le_mul (pow_le_pow_of_le_one (norm_nonneg r) hr.le hn)
        (mul_le_mul (hi _) (hi _) (norm_nonneg _) hM.le) (by positivity) (by positivity)
    _ = _ := mul_comm _ _

private theorem dTerm_summable (r : ℂ) (hr : ‖r‖ < 1) (k : ℕ) :
    Summable (dTerm r k) :=
  .of_norm (dTerm_norm_summable r hr k)

private theorem div_scale_cancel (a b d : ℂ) (hd : d ≠ 0) :
    d * (a / (b * d)) = a / b := by
  rw [← mul_div_assoc, mul_comm d a, mul_div_mul_right _ _ hd]

private theorem dSum_step (r : ℂ) (hr : ‖r‖ < 1) (k : ℕ) :
    dSum r k = dSum r (k + 1) := by
  have hs := dTerm_summable r hr k
  let a (n : ℕ) := r ^ n * dTerm r k n
  let b (n : ℕ) := (1 - r ^ n) * dTerm r k n
  have ha : Summable a := by
    apply (dTerm_norm_summable r hr k).of_norm_bounded
    intro n
    simp only [a, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_norm_le r hr n)
  have hbn (n : ℕ) : b n = dTerm r k n - a n := by dsimp [a, b]; ring
  have hb : Summable b := (hs.sub ha).congr fun n => (hbn n).symm
  have ha' (n : ℕ) : a n = (1 - r ^ (n + k + 1)) * dTerm r (k + 1) n := by
    simp only [a, dTerm]
    rw [show n + (k + 1) = n + k + 1 by omega, qp_last r r (n+k), ← pow_succ',
      Nat.mul_succ, pow_add]
    have hh := Q_ne r hr (n + k + 1)
    rw [qp_last, ← pow_succ'] at hh
    rw [← pow_add r (n+k) 1, ← mul_assoc (qp r r n), div_scale_cancel _ _ _ (right_ne_zero_of_mul hh)]
    ring
  have hb' (n : ℕ) : b (n + 1) = r ^ (n + k + 1) * dTerm r (k + 1) n := by
    simp only [b, dTerm]
    rw [qp_last r r n, ← pow_succ', show n + 1 + k = n + (k + 1) by omega,
      show (n + 1) * (n + (k+1)) = n * (n + (k+1)) + (n+k+1) by ring, pow_add]
    have hh := Q_ne r hr (n + 1)
    rw [qp_last, ← pow_succ'] at hh
    rw [← pow_add r n 1, mul_right_comm (qp r r n), div_scale_cancel _ _ _ (right_ne_zero_of_mul hh)]
    ring
  have hzero : b 0 = 0 := by simp [b]
  unfold dSum
  calc
    _ = ∑' n, (a n + b n) := tsum_congr (fun n => by rw [hbn]; ring)
    _ = (∑' n, a n) + ∑' n, b (n+1) := by
      rw [ha.tsum_add hb, hb.tsum_eq_zero_add, hzero, zero_add]
    _ = ∑' n, (a n + b (n+1)) := (ha.tsum_add ((summable_nat_add_iff 1).mpr hb)).symm
    _ = _ := tsum_congr (fun n => by rw [ha', hb']; ring)

private theorem dSum_const (r : ℂ) (hr : ‖r‖ < 1) (k : ℕ) :
    dSum r k = dSum r 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (dSum_step r hr k).symm.trans ih

private def diagonalEquiv : ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ ℕ × ℕ where
  toFun := Sum.elim (fun p => (p.2 + p.1, p.2)) (fun p => (p.2, p.2 + (p.1 + 1)))
  invFun := fun p =>
    if p.2 ≤ p.1 then Sum.inl (p.1 - p.2, p.2) else Sum.inr (p.2 - p.1 - 1, p.1)
  left_inv := by
    rintro (⟨k, n⟩ | ⟨k, n⟩)
    · simp [show n ≤ n + k by omega]
    · simp [show ¬ n + (k + 1) ≤ n by omega]
  right_inv := by
    rintro ⟨i, j⟩
    change Sum.elim _ _ (if j ≤ i then Sum.inl (i-j,j) else Sum.inr (j-i-1,i)) = _
    split
    · apply Prod.ext
      · dsimp
        omega
      · rfl
    · apply Prod.ext
      · rfl
      · dsimp
        omega

private def jTerm (r z : ℂ) (n : ℕ) : ℂ := r ^ tri n * z ^ n

private def jSum (r z : ℂ) : ℂ := ∑' n, jTerm r z n

private theorem jTerm_summable (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ ≤ 1) :
    Summable (jTerm r z) := by
  unfold jTerm
  simpa only [mul_one] using
    weighted_summable r z hr hz (f := fun _ => 1) (M := 1) (by simp)

private theorem diagonal_term (r u v : ℂ) (huv : u * v = r) (k n : ℕ) :
    eTerm r u (n+k) * eTerm r v n = jTerm r u k * dTerm r k n := by
  unfold eTerm jTerm dTerm
  rw [div_mul_div_comm, ← mul_div_assoc, mul_comm (qp r r (n + k)) (qp r r n)]
  apply congrArg (fun w : ℂ => w / (qp r r n * qp r r (n + k)))
  have he : tri (n + k) + tri n + n = tri k + n * (n + k) := by
    rw [tri_add, Nat.mul_add, tri_mul_two]
    omega
  calc
    _ = r ^ (tri (n + k) + tri n) * (u * v) ^ n * u ^ k := by
      rw [pow_add r, mul_pow, pow_add u]
      ring
    _ = _ := by
      rw [huv, ← pow_add, he, pow_add]
      ring

private theorem j_prod (r u v : ℂ) (huv : u * v = r) (hr : ‖r‖ < 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    pp r (-u) * pp r (-v) = dSum r 0 * (jSum r u + jSum r v - 1) := by
  let F (p : ℕ × ℕ) := eTerm r u p.1 * eTerm r v p.2
  have hsu := eTerm_summable r u hr hu
  have hsv := eTerm_summable r v hr hv
  have hs : Summable F := by
    apply Summable.of_norm
    simpa only [F, norm_mul] using
      (eTerm_norm_summable r u hr hu).mul_of_nonneg (eTerm_norm_summable r v hr hv)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  let G := F ∘ diagonalEquiv
  have hg : Summable G := diagonalEquiv.summable_iff.mpr hs
  have hl (k n : ℕ) : G (Sum.inl (k,n)) = jTerm r u k * dTerm r k n :=
    diagonal_term r u v huv k n
  have hh (k n : ℕ) : G (Sum.inr (k,n)) = jTerm r v (k+1) * dTerm r (k+1) n := by
    change eTerm r u n * eTerm r v (n+(k+1)) = _
    rw [mul_comm]
    exact diagonal_term r v u ((mul_comm v u).trans huv) (k+1) n
  rw [← eSum_eq_pp r u hr hu, ← eSum_eq_pp r v hr hv, eSum, eSum, hsu.tsum_mul_tsum hsv hs,
    ← diagonalEquiv.tsum_eq F]
  change (∑' p, G p) = _
  rw [(hg.comp_injective Sum.inl_injective).tsum_sum (hg.comp_injective Sum.inr_injective)]
  have hl_sum (k : ℕ) : (∑' n, G (Sum.inl (k,n))) = jTerm r u k * dSum r 0 := by
    simp only [hl, tsum_mul_left]
    change jTerm r u k * dSum r k = _
    rw [dSum_const r hr]
  have hr_sum (k : ℕ) : (∑' n, G (Sum.inr (k,n))) = jTerm r v (k+1) * dSum r 0 := by
    simp only [hh, tsum_mul_left]
    change jTerm r v (k+1) * dSum r (k+1) = _
    rw [dSum_const r hr]
  have hleft : (∑' p, G (Sum.inl p)) = (∑' k : ℕ, ∑' n : ℕ, G (Sum.inl (k,n))) := by
    simpa only [Function.comp_def] using (hg.comp_injective Sum.inl_injective).tsum_prod'
      (fun k => ((dTerm_summable r hr k).mul_left (jTerm r u k)).congr fun n => (hl k n).symm)
  have hright : (∑' p, G (Sum.inr p)) = (∑' k : ℕ, ∑' n : ℕ, G (Sum.inr (k,n))) := by
    simpa only [Function.comp_def] using (hg.comp_injective Sum.inr_injective).tsum_prod'
      (fun k => ((dTerm_summable r hr (k+1)).mul_left (jTerm r v (k+1))).congr
        fun n => (hh k n).symm)
  rw [hleft, hright]
  simp only [hl_sum, hr_sum, tsum_mul_right]
  change jSum r u * dSum r 0 + (∑' n, jTerm r v (n+1)) * dSum r 0 = _
  have hcut := (jTerm_summable r v hr hv).tsum_eq_zero_add
  change jSum r v = jTerm r v 0 + ∑' n, jTerm r v (n+1) at hcut
  rw [show jTerm r v 0 = 1 by simp [jTerm, tri]] at hcut
  linear_combination -dSum r 0 * hcut

private theorem dSum_ne (r : ℂ) (hr : ‖r‖ < 1) : dSum r 0 ≠ 0 := by
  have h := j_prod r r 1 (mul_one r) hr hr.le (by simp)
  have hn := pp_plus_ne r r hr hr
  intro hh
  rw [hh, zero_mul, pp_at_one r hr] at h
  exact (mul_ne_zero hn (mul_ne_zero (by norm_num) hn)) h

private theorem jSum_one (r : ℂ) (hr : ‖r‖ < 1) : jSum r 1 = 1 + jSum r r := by
  unfold jSum
  rw [(jTerm_summable r 1 hr (by simp)).tsum_eq_zero_add]
  simp only [jTerm, tri, pow_zero, one_pow, mul_one, ← pow_add]

private theorem j_parity (s : ℂ) (hs : ‖s‖ < 1) :
    jSum (s ^ 2) s = jSum (s ^ 8) (s ^ 4) + s * jSum (s ^ 8) (s ^ 8) := by
  have hq := pow_lt s hs (n := 2) (by decide)
  unfold jSum
  rw [← sum_even_odd (jTerm_summable (s^2) s hq hs.le), ← tsum_mul_left]
  congr 1
  · apply tsum_congr
    intro n
    simp only [jTerm, tri_even, ← pow_mul, ← pow_add]
    congr 1
    ring
  · apply tsum_congr
    intro n
    simp only [jTerm, tri_odd, ← pow_mul, ← pow_add]
    rw [show s * s ^ (8 * tri n + 8 * n) = s ^ (1 + (8 * tri n + 8 * n)) by
      rw [pow_add s 1, pow_one, pow_add s (8 * tri n) (8 * n)]]
    congr 1
    ring

private theorem H_eval (s : ℂ) (hs : ‖s‖ < 1) (hs0 : s ≠ 0) :
    H (s ^ 2) 0 ≠ 0 ∧
      H (s ^ 2) 1 / H (s ^ 2) 0 = (pp (s ^ 8) (-(s ^ 8)) / pp (s ^ 8) (-(s ^ 4))) ^ 2 := by
  let q := s ^ 2
  let R := s ^ 8
  let X := s ^ 4
  have hq : ‖q‖ < 1 := pow_lt s hs (by decide)
  have hR : ‖R‖ < 1 := pow_lt s hs (by decide)
  have hX : ‖X‖ < 1 := pow_lt s hs (by decide)
  have h1 := H_sign s hs
  have h2 := H_sign (-s) (by simpa only [norm_neg] using hs)
  rw [neg_sq, neg_neg] at h2
  have j1 := j_prod q s s (pow_two s).symm hq hs.le hs.le
  have j2 := j_prod q (-s) (-s) (by rw [neg_mul_neg]; exact (pow_two s).symm) hq
    (by simpa only [norm_neg] using hs.le) (by simpa only [norm_neg] using hs.le)
  have p1 := j_parity s hs
  have p2 := j_parity (-s) (by simpa only [norm_neg] using hs)
  simp only [show (-s)^2 = q by rw [neg_sq], show (-s)^4 = X by ring,
    show (-s)^8 = R by ring] at p2
  change jSum q s = jSum R X + s * jSum R R at p1
  rw [← pow_two] at j1
  rw [neg_neg, ← pow_two] at j2
  rw [j1, p1] at h1
  rw [j2, p2] at h2
  have h0 : H q 0 = dSum q 0 * (2 * jSum R X - 1) := by
    linear_combination (h1 + h2) / 2
  have h1' : H q 1 = dSum q 0 * jSum R R := by
    apply (mul_left_inj' hs0).mp
    linear_combination (h1 - h2) / 4
  have j3 := j_prod R X X (by dsimp [R, X]; ring) hR hX.le hX.le
  have j4 := j_prod R R 1 (mul_one R) hR hR.le (by simp)
  rw [← pow_two, ← two_mul] at j3
  rw [pp_at_one R hR, jSum_one R hR] at j4
  have j4' : pp R (-R)^2 = dSum R 0 * jSum R R := by linear_combination j4 / 2
  have hA := pp_plus_ne R X hR hX
  have hw : 2 * jSum R X - 1 ≠ 0 := by
    intro he
    rw [he, mul_zero] at j3
    exact (pow_ne_zero _ hA) j3
  have h0' : H q 0 ≠ 0 := h0 ▸ mul_ne_zero (dSum_ne q hq) hw
  refine ⟨h0', ?_⟩
  rw [h0, h1', div_pow, j3, j4']
  field_simp [dSum_ne q hq, dSum_ne R hR, hw]

private theorem proposed_value (s : ℂ) (hs : ‖s‖ < 1) (hs0 : s ≠ 0) :
    let q := s ^ 2
    HasContinuedFractionValue (2*s)
      (fun k => q ^ (k + 1) * (1 + q ^ (k + 1)) ^ 2)
      (fun k => 1 - q ^ (2 * k + 1))
      (2 * s * (pp (s ^ 8) (-(s ^ 8)) / pp (s ^ 8) (-(s ^ 4))) ^ 2) := by
  dsimp only
  let q := s ^ 2
  have hq : ‖q‖ < 1 := pow_lt s hs (by decide)
  obtain ⟨h0, hratio⟩ := H_eval s hs hs0
  rw [← hratio, ← mul_div_assoc]
  refine continuant_value _ _ (H q) (2*s) _ ‖q‖ 5 (norm_nonneg _) hq (by norm_num)
    ?_ (H_limit q hq) h0 ?_ (H_step q hq)
  · have hp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (pow_lt q hq (n := 2) (by decide))).mul_const q
    simpa only [pow_add, pow_mul, pow_one, zero_mul, sub_zero] using tendsto_const_nhds.sub hp
  · intro k
    have ha : ‖q ^ (k + 1)‖ ≤ ‖q‖ ^ k := by
      rw [norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
    have hab : ‖1 + q ^ (k + 1)‖ ≤ 2 := by
      have hh := norm_add_le (1 : ℂ) (q ^ (k + 1))
      rw [norm_one] at hh
      linarith [pow_norm_le q hq (k + 1)]
    have hA : ‖q ^ (k + 1) * (1 + q ^ (k + 1)) ^ 2‖ ≤ 4 * ‖q‖ ^ k := by
      rw [norm_mul, norm_pow (1 + q ^ (k + 1))]
      have hh : ‖1 + q ^ (k + 1)‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 + q ^ (k + 1))]
      calc
        _ ≤ ‖q‖ ^ k * 4 := mul_le_mul ha hh (by positivity) (by positivity)
        _ = _ := mul_comm _ _
    have hB : ‖1 - q ^ (2 * k + 1)‖ ≤ 1 + ‖q‖ ^ k := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]
      exact add_le_add_right (pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)) 1
    linarith

end
end Octic
end OMA

open OMA.Octic

theorem OMA.solution : type_of% @OMA.S_mo_211053.main := by
  intro t ht
  let w : ℂ := 2 * Real.pi * Complex.I * t
  let s : ℂ := Complex.exp (w / 2)
  let c : ℂ := (Real.sqrt 2 : ℂ) * Complex.exp (w / 4)
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hq : s ^ 2 = nome t := by
    rw [pow_two, ← Complex.exp_add]
    congr 1
    dsimp [w, nome]
    ring
  have hs : ‖s‖ < 1 := by
    rw [← hq, norm_pow] at ht
    nlinarith [norm_nonneg s]
  have hc : c ^ 2 = 2 * s := by
    dsimp [c, s]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat,
      pow_two, ← Complex.exp_add]
    congr 2
    ring
  have hx : ‖(nome t) ^ 2‖ < 1 := pow_lt _ ht (by decide)
  let v := pp (s ^ 8) (-(s ^ 8)) / pp (s ^ 8) (-(s ^ 4))
  refine ⟨c * v, ?_, ?_⟩
  · change HasContinuedFractionValue c _ _ (c * v)
    have h := octic_value ((nome t) ^ 2) c hx
    rw [← hq, ← pow_mul, show 2 * 2 = 4 by decide, ← pow_mul, show 4 * 2 = 8 by decide] at h
    have hname : s ^ 4 = (nome t) ^ 2 := by rw [← hq, ← pow_mul]
    simpa only [hname, v] using h
  · change HasContinuedFractionValue (2*s) _ _ ((c * v) ^ 2)
    rw [mul_pow, hc]
    simpa only [hq, v] using proposed_value s hs hs0
