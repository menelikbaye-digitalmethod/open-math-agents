import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.Filter.Finite

-- Reduction of WeierstrassCurve.Affine.Rat.weakBSD.R3.H4
-- Credit: @alex036

/-! Recover the central derivatives from finite sums of the elliptic Dirichlet
coefficients on the half-plane of absolute convergence.
Use Taylor orders below K and Dirichlet indices below 4096^K. The omitted
Dirichlet tail is bounded by a constant times (3/4)^K. For each m ≥ 1,
the finite weight on a_m is (−log m)^j / m^4 times the Taylor polynomial
of exp(3 log m) of orders strictly below K.

The first input follows classically from modularity and absolute convergence.
The next two are arithmetic estimates on finite sums. They ask for cancellation
below the rational rank and a positive gap somewhere through that rank, on
curves for which the first two finite-sum limits vanish. The index giving the
gap can change with the cutoffs. Those two estimates remain open. -/

open Filter
open scoped BigOperators Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2

/-- Entire continuation and absolute summability at one interior point. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ F, HasseWeil.HasAnalyticContinuation E F) ∧
      LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3

/-- Cancellation of the finite coefficient sums below the Mordell–Weil rank. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∀ j < Module.finrank ℤ E.Point, Tendsto (T j) atTop (𝓝 0)

/-- A fixed positive gap recurs among the finitely many orders up to the rank. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let T (j K : ℕ) : ℂ :=
      ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k
    (∀ j < 2, Tendsto (T j) atTop (𝓝 0)) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ K in atTop, ∃ j ≤ Module.finrank ℤ E.Point, ε ≤ ‖T j K‖

/-- Simultaneous bound for all Taylor orders below K at an omitted
Dirichlet index n, once n is at least the explicit cutoff 4096^K. -/
theorem diagonal_log_kernel_bound (j K : ℕ) {n : ℝ} (hn : (4096 : ℝ) ^ K ≤ n) :
    (Real.log n) ^ j * (∑ k ∈ Finset.range K, (3 * Real.log n) ^ k / k.factorial) ≤
      ((4 : ℝ) ^ j * j.factorial) * ((3 / 4 : ℝ) ^ K) * n := by
  have hn1 : 1 ≤ n := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4096)).trans hn
  let x := Real.log n
  have hx : 0 ≤ x := Real.log_nonneg hn1
  have he : Real.exp x = n := Real.exp_log (zero_lt_one.trans_le hn1)
  have hj : x ^ j ≤ ((4 : ℝ) ^ j * j.factorial) * Real.exp (x / 4) := by
    have h := Real.pow_div_factorial_le_exp (x / 4) (by positivity) j
    have h' := (div_le_iff₀ (by positivity : (0:ℝ) < j.factorial)).mp h
    rw [div_pow, div_le_iff₀ (by positivity)] at h'
    nlinarith only [h']
  have hK : ∑ k ∈ Finset.range K, (3*x)^k / k.factorial ≤
      (6:ℝ)^K * Real.exp (x/2) := by
    calc
      _ ≤ ∑ k ∈ Finset.range K, (6:ℝ)^K * ((x/2)^k / k.factorial) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [show 3*x = 6*(x/2) by ring, mul_pow, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) (Finset.mem_range.mp hk).le) (by positivity)
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) K) (by positivity)
  have hlog := Real.log_le_log (by positivity : 0 < (4096:ℝ)^K) hn
  have h4096 : Real.log 4096 = 4 * Real.log 8 := by
    rw [show (4096:ℝ) = 8 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_pow, h4096] at hlog
  have h8 : (8:ℝ)^K ≤ Real.exp (x/4) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 8), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [x]
    linarith
  have he3 : Real.exp (x/4) * Real.exp (x/2) * Real.exp (x/4) = n := by
    rw [← Real.exp_add, ← Real.exp_add, show x/4+x/2+x/4=x by ring, he]
  calc
    _ ≤ (((4:ℝ)^j * j.factorial) * Real.exp (x/4)) * (6^K * Real.exp (x/2)) :=
      mul_le_mul hj hK (by positivity) (by positivity)
    _ = ((4:ℝ)^j * j.factorial) * (3/4:ℝ)^K *
        (Real.exp (x/4) * Real.exp (x/2) * 8^K) := by
      rw [show (6:ℝ)^K = (3/4:ℝ)^K * 8^K by rw [← mul_pow]; norm_num]
      ring
    _ ≤ _ := by
      rw [← he3]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by positivity)) (by positivity)

theorem norm_logMul_iterate (a : ℕ → ℂ) (k n : ℕ) :
    ‖(LSeries.logMul^[k] a) n‖ = (Real.log n)^k * ‖a n‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, norm_mul, ih,
      ← Complex.natCast_log, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_natCast_nonneg n), pow_succ']
    ring

/-- Pointwise majorant for the omitted Dirichlet tail, summable over n
if the original Dirichlet series is absolutely convergent at 3. -/
theorem diagonal_pointwise_bound (a : ℕ → ℂ) (j K n : ℕ) (hn : 4096 ^ K ≤ n) :
    ∑ k ∈ Finset.range K, ‖(k.factorial : ℂ)⁻¹ *
      ((-1:ℂ)^(k+j) * LSeries.term (LSeries.logMul^[k+j] a) 4 n) * (1-4:ℂ)^k‖ ≤
      ((4:ℝ)^j * j.factorial) * (3/4:ℝ)^K * ‖LSeries.term a 3 n‖ := by
  have hn' : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 4096 ^ K) hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn'
  have hK := diagonal_log_kernel_bound j K (n := n) (by exact_mod_cast hn)
  have hterm (k : ℕ) : ‖(k.factorial : ℂ)⁻¹ *
      ((-1:ℂ)^(k+j) * LSeries.term (LSeries.logMul^[k+j] a) 4 n) * (1-4:ℂ)^k‖ =
     (‖a n‖ / (n:ℝ)^4) * (Real.log n)^j * ((3 * Real.log n)^k / k.factorial) := by
    rw [show (1 - 4:ℂ) = -3 by norm_num]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv,
      Complex.norm_natCast, Complex.norm_ofNat, LSeries.norm_term_eq, if_neg hn',
      norm_logMul_iterate, pow_add, mul_pow, show (4:ℂ).re = 4 by norm_num, Real.rpow_ofNat]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_assoc, LSeries.norm_term_eq, if_neg hn', show (3:ℂ).re=3 by norm_num,
    Real.rpow_ofNat]
  calc
    _ ≤ (‖a n‖ / (n:ℝ)^4) * ((((4:ℝ)^j * j.factorial) * (3/4:ℝ)^K) * n) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by field_simp

/-- A summable majorant need only dominate the terms omitted from the finite sum. -/
theorem norm_tsum_sub_partial_bound {g : ℕ → ℂ} {w : ℕ → ℝ} {N : ℕ} {C : ℝ}
    (hg : Summable g) (hw : Summable w) (hw0 : ∀ n, 0 ≤ w n) (hC : 0 ≤ C)
    (h : ∀ n, N ≤ n → ‖g n‖ ≤ C * w n) :
    ‖(∑' n, g n) - ∑ n ∈ Finset.range N, g n‖ ≤ C * ∑' n, w n := by
  rw [← hg.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hw' := (summable_nat_add_iff N).mpr hw
  have hdom (n : ℕ) : ‖g (n + N)‖ ≤ C * w (n + N) := h _ (Nat.le_add_left N n)
  have hg' : Summable (fun n ↦ ‖g (n + N)‖) :=
    (hw'.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  have ht : (∑' n, w (n + N)) ≤ ∑' n, w n := by
    rw [← hw.sum_add_tsum_nat_add N]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ ↦ hw0 n)
  calc
    ‖∑' n, g (n + N)‖ ≤ ∑' n, ‖g (n + N)‖ := norm_tsum_le_tsum_norm hg'
    _ ≤ ∑' n, C * w (n + N) :=
      hg'.tsum_le_tsum hdom (hw'.mul_left C)
    _ = C * ∑' n, w (n + N) := tsum_mul_left
    _ ≤ C * ∑' n, w n := mul_le_mul_of_nonneg_left ht hC

/-- A fixed exponential cutoff turns the finite Taylor and Dirichlet samples
into a single sequence converging to the central derivative. -/
theorem central_derivative_diagonal {a : ℕ → ℂ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hgerm : F =ᶠ[𝓝 4] LSeries a)
    (ha : LSeriesSummable a 3) (j : ℕ) :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (k + j) * (∑ n ∈ Finset.range (4096 ^ K),
          LSeries.term (LSeries.logMul^[k + j] a) 4 n)) * (1 - 4 : ℂ) ^ k)
      atTop (𝓝 (iteratedDeriv j F 1)) := by
  have hs : LSeries.abscissaOfAbsConv a < (4 : ℂ).re :=
    lt_of_le_of_lt ha.abscissaOfAbsConv_le (by norm_num)
  let term (k n : ℕ) := (k.factorial : ℂ)⁻¹ *
     ((-1:ℂ)^(k+j) * LSeries.term (LSeries.logMul^[k+j] a) 4 n) * (1-4:ℂ)^k
  let col (K n : ℕ) := ∑ k ∈ Finset.range K, term k n
  let row (K : ℕ) := ∑ k ∈ Finset.range K, (k.factorial : ℂ)⁻¹ *
     ((-1:ℂ)^(k+j) * LSeries (LSeries.logMul^[k+j] a) 4) * (1-4:ℂ)^k
  have hcol (K : ℕ) : HasSum (col K) (row K) := by
    induction K with
    | zero => simp [col, row, hasSum_zero]
    | succ K ih =>
      have hsum : LSeriesSummable (LSeries.logMul^[K+j] a) 4 :=
        LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rwa [LSeries.absicssaOfAbsConv_logPowMul])
      simp only [col, row, Finset.sum_range_succ]
      exact ih.add (((hsum.hasSum.mul_left _).mul_left _).mul_right _)
  have hd : Differentiable ℂ (iteratedDeriv j F) :=
    (hF.contDiff : ContDiff ℂ (j + 1) F).differentiable_iteratedDeriv' j
  have houter : Tendsto row atTop (𝓝 (iteratedDeriv j F 1)) := by
    apply HasSum.tendsto_sum_nat
    apply (Complex.hasSum_taylorSeries_of_entire hd 4 1).congr_fun
    intro k
    have hkj : iteratedDeriv k (iteratedDeriv j F) = iteratedDeriv (k+j) F := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
    rw [hkj, (hgerm.iteratedDeriv (k+j)).eq_of_nhds, LSeries_iteratedDeriv (k+j) hs]
    simp only [smul_eq_mul]
    ring
  let w (n : ℕ) := ‖LSeries.term a 3 n‖
  have hw : Summable w := ha.norm
  let C := (4:ℝ)^j * j.factorial
  let D (K : ℕ) := ∑ n ∈ Finset.range (4096^K), col K n
  have hbound (K : ℕ) : ‖D K - row K‖ ≤ (C * (3/4:ℝ)^K) * ∑' n, w n := by
    rw [norm_sub_rev, ← (hcol K).tsum_eq]
    apply norm_tsum_sub_partial_bound (hcol K).summable hw (fun n => norm_nonneg _) (by dsimp [C]; positivity)
    intro n hn
    exact (norm_sum_le _ _).trans (diagonal_pointwise_bound a j K n hn)
  have hratio := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3/4:ℝ) < 1)
  have hzero : Tendsto (fun K : ℕ => (C * (3/4:ℝ)^K) * ∑' n, w n) atTop (𝓝 0) := by
    simpa using (hratio.const_mul C).mul_const (∑' n, w n)
  have hlim : Tendsto D atTop (𝓝 (iteratedDeriv j F 1)) := by
    simpa only [sub_add_cancel, zero_add] using (squeeze_zero_norm hbound hzero).add houter
  apply hlim.congr
  intro K
  simp only [D, col, term, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The meromorphic representative may take an arbitrary value at the centre.
Its order still detects the first nonzero derivative of the analytic representative. -/
theorem central_derivatives_of_order {L F : ℂ → ℂ} {r : ℕ}
    (hF : AnalyticAt ℂ F 1) (hgerm : L =ᶠ[𝓝[≠] 1] F)
    (horder : meromorphicOrderAt L 1 = r) :
    (∀ j < r, iteratedDeriv j F 1 = 0) ∧ iteratedDeriv r F 1 ≠ 0 := by
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp
  rw [meromorphicOrderAt_congr hgerm, hF.meromorphicOrderAt_eq] at horder
  exact ENat.map_natCast_inj.mp (horder.trans (ENat.map_natCast (Nat.cast : ℕ → ℤ) r).symm)

/-- A fixed positive gap may be witnessed by a different index at each truncation.
Finitely many indices have a common eventual bound if all their limits vanish. -/
theorem rank_eq_of_frequent_gap {α : Type*} {l : Filter α}
    {T : ℕ → α → ℂ} {M : ℕ → ℂ} {n r : ℕ}
    (hlimit : ∀ j, Tendsto (T j) l (𝓝 (M j)))
    (hfirst : (∀ j < n, M j = 0) ∧ M n ≠ 0)
    (hcancel : ∀ j < r, Tendsto (T j) l (𝓝 0))
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ q in l, ∃ j ≤ r, ε ≤ ‖T j q‖) : n = r := by
  obtain ⟨ε, hε, hlarge⟩ := hgap
  have : NeBot l := (frequently_true_iff_neBot l).mp (hlarge.mono fun _ _ ↦ trivial)
  apply Nat.le_antisymm
  · by_contra! below
    have hsmall : ∀ᶠ q in l, ∀ j : Fin (r + 1), ‖T j q‖ < ε := by
      apply eventually_all.mpr
      intro j
      have hzero := hlimit j
      rw [hfirst.1 j (by omega)] at hzero
      have hn := hzero.norm
      simpa only [norm_zero] using hn.eventually_lt_const (by simpa using hε)
    obtain ⟨q, ⟨j, hj, hbig⟩, hall⟩ := (hlarge.and_eventually hsmall).exists
    exact (hall ⟨j, by omega⟩).not_ge hbig
  · by_contra! below
    exact hfirst.2 (tendsto_nhds_unique (hlimit n) (hcancel n below))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H4 := by
  intro analytic cancellation gap E hE L n hL hn horder
  obtain ⟨⟨F, hF⟩, hsum⟩ := analytic E
  let a : ℕ → ℂ := fun m ↦ (E.LFunction m : ℂ)
  have hdiff : Differentiable ℂ F := fun z ↦ (hF.1 z).differentiableAt
  have hagree : F =ᶠ[𝓝 4] LSeries a := by
    filter_upwards [(Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (by norm_num : (3 / 2 : ℝ) < (4 : ℂ).re)] with s hs
    exact hF.2 s hs
  have hlimits := central_derivative_diagonal hdiff hagree hsum
  have hfirst := central_derivatives_of_order (hF.1 1)
    (hL.unique hF.hasMeromorphicContinuation 1) horder
  have hlow (j : ℕ) (hj : j < 2) := (hfirst.1 j (lt_of_lt_of_le hj hn))
  have hstart (j : ℕ) (hj : j < 2) := (hlow j hj) ▸ hlimits j
  exact (rank_eq_of_frequent_gap hlimits hfirst (cancellation E hstart)
    (gap E hstart)).symm

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2
