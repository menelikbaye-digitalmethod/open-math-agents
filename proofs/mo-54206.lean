import OMAStatements.S_mo_54206

open scoped Topology
open Set Filter Metric MeasureTheory

namespace OMA.S_mo_54206.Proof

/-! ### Part 1: Monotonicity of `I'_α / I_α` via power-series reduction and Riccati ODE -/

private lemma gamma_add_nat_ge {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    Real.Gamma (α + 1) ≤ Real.Gamma (α + (k : ℝ) + 1) ∧
    0 < Real.Gamma (α + (k : ℝ) + 1) := by
  induction k with
  | zero =>
    have hpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    simp only [Nat.cast_zero, add_zero]
    exact ⟨le_rfl, hpos⟩
  | succ k ih =>
    have hne : α + (k : ℝ) + 1 ≠ 0 := by positivity
    have hstep : Real.Gamma (α + ((k + 1 : ℕ) : ℝ) + 1) =
        (α + (k : ℝ) + 1) * Real.Gamma (α + (k : ℝ) + 1) := by
      have heq : α + ((k + 1 : ℕ) : ℝ) + 1 = (α + (k : ℝ) + 1) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one hne]
    rw [hstep]
    have hge1 : 1 ≤ α + (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact ⟨le_trans ih.1 (le_mul_of_one_le_left ih.2.le hge1), mul_pos (by linarith) ih.2⟩

private lemma summable_powerSeries {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n : ℕ, |a n| ≤ M / (n.factorial : ℝ)) (u : ℝ) :
    Summable (fun n : ℕ => a n * u ^ n) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |u|).mul_left M) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |a n| * |u| ^ n ≤ (M / (n.factorial : ℝ)) * |u| ^ n :=
        mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (abs_nonneg u) n)
    _ = M * (|u| ^ n / (n.factorial : ℝ)) := by ring

private lemma hasDerivAt_powerSeries {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, |a n| ≤ M / (n.factorial : ℝ)) (u : ℝ) :
    HasDerivAt (fun z : ℝ => ∑' n : ℕ, a n * z ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a (n + 1) * u ^ n) u := by
  let R : ℝ := |u| + 1
  have hR_pos : 0 < R := by positivity
  let t : Set ℝ := Metric.ball 0 R
  have ht_open : IsOpen t := Metric.isOpen_ball
  have ht_preconn : IsPreconnected t := (convex_ball (0 : ℝ) R).isPreconnected
  have h0_mem : (0 : ℝ) ∈ t := Metric.mem_ball_self hR_pos
  have hu_mem : u ∈ t := by
    simp only [t, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, R]
    linarith
  let g : ℕ → ℝ → ℝ := fun n y => a n * y ^ n
  let g' : ℕ → ℝ → ℝ := fun n y => a n * ((n : ℝ) * y ^ (n - 1))
  let v : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | k + 1 => M * (R ^ k / (k.factorial : ℝ))
  have hv_sum : Summable v := by
    rw [← summable_nat_add_iff 1]
    simpa [v] using (Real.summable_pow_div_factorial R).mul_left M
  have hg_deriv : ∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y := fun n y _ =>
    (hasDerivAt_pow n y).const_mul (a n)
  have hg'_bound : ∀ n y, y ∈ t → ‖g' n y‖ ≤ v n := by
    intro n y hy
    have hyR : |y| ≤ R := by
      have : |y| < R := by simpa [t, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hy
      exact le_of_lt this
    cases n with
    | zero => simp [g', v]
    | succ k =>
      simp only [g', v, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_pow,
        Nat.abs_cast]
      have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h1 : |a (k + 1)| ≤ M / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by
        simpa [hfac] using ha (k + 1)
      have h2 : |y| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg y) hyR k
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      calc |a (k + 1)| * (((k + 1 : ℕ) : ℝ) * |y| ^ k)
          ≤ (M / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))) *
              (((k + 1 : ℕ) : ℝ) * R ^ k) := by gcongr
        _ = M * (R ^ k / (k.factorial : ℝ)) := by field_simp
  have hg0_sum : Summable (fun n : ℕ => g n 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [g, zero_pow hn0]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hv_sum ht_open ht_preconn
    hg_deriv hg'_bound h0_mem hg0_sum hu_mem
  have hg'_sum : Summable (fun n : ℕ => g' n u) :=
    Summable.of_norm_bounded hv_sum fun n => hg'_bound n u hu_mem
  have htsum_eq : ∑' n : ℕ, g' n u = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * a (n + 1) * u ^ n := by
    rw [hg'_sum.tsum_eq_zero_add]
    simp only [g', Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1
    ext n
    ring
  rwa [htsum_eq] at hderiv

private noncomputable def coeffI (α : ℝ) (k : ℕ) : ℝ :=
  1 / ((4 : ℝ) ^ k * (k.factorial : ℝ) * Real.Gamma (α + (k : ℝ) + 1))

private noncomputable def seriesG (α u : ℝ) : ℝ :=
  ∑' k : ℕ, coeffI α k * u ^ k

private noncomputable def seriesG1 (α u : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * coeffI α (k + 1) * u ^ k

private noncomputable def seriesG2 (α u : ℝ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * coeffI α (k + 2)) * u ^ k

private lemma coeffI_pos {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 0 < coeffI α k := by
  dsimp [coeffI]
  have hG := (gamma_add_nat_ge hα k).2
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  positivity

private lemma coeffI_succ_mul {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * coeffI α (k + 1) = coeffI α k / (4 * (α + (k : ℝ) + 1)) := by
  dsimp [coeffI]
  have hne : α + (k : ℝ) + 1 ≠ 0 := by positivity
  have hG : Real.Gamma (α + ((k + 1 : ℕ) : ℝ) + 1) =
      (α + (k : ℝ) + 1) * Real.Gamma (α + (k : ℝ) + 1) := by
    have heq : α + ((k + 1 : ℕ) : ℝ) + 1 = (α + (k : ℝ) + 1) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_add_one hne]
  have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hG0 : Real.Gamma (α + (k : ℝ) + 1) ≠ 0 := ne_of_gt (gamma_add_nat_ge hα k).2
  have hfac0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hG, hfac, pow_succ]
  field_simp

private lemma coeffI_bound {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    |coeffI α k| ≤ (1 / Real.Gamma (α + 1)) / (k.factorial : ℝ) := by
  rw [abs_of_pos (coeffI_pos hα k)]
  dsimp [coeffI]
  have hG := gamma_add_nat_ge hα k
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  calc Real.Gamma (α + 1) * (k.factorial : ℝ)
      = 1 * (k.factorial : ℝ) * Real.Gamma (α + 1) := by ring
    _ ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) * Real.Gamma (α + (k : ℝ) + 1) := by gcongr; exact hG.1

private lemma coeffI1_bound {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    |((k + 1 : ℕ) : ℝ) * coeffI α (k + 1)| ≤ (1 / Real.Gamma (α + 1)) / (k.factorial : ℝ) := by
  rw [coeffI_succ_mul hα k]
  have hc_pos : 0 < coeffI α k := coeffI_pos hα k
  have hden : 1 ≤ 4 * (α + (k : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  rw [abs_of_pos (div_pos hc_pos (by linarith))]
  calc coeffI α k / (4 * (α + (k : ℝ) + 1))
      ≤ coeffI α k / 1 := div_le_div_of_nonneg_left hc_pos.le (by norm_num) hden
    _ = |coeffI α k| := by rw [div_one, abs_of_pos hc_pos]
    _ ≤ (1 / Real.Gamma (α + 1)) / (k.factorial : ℝ) := coeffI_bound hα k

private lemma hasDerivAt_seriesG {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    HasDerivAt (seriesG α) (seriesG1 α u) u := by
  have hM : 0 ≤ 1 / Real.Gamma (α + 1) := by
    exact div_nonneg zero_le_one (Real.Gamma_pos_of_pos (by linarith)).le
  exact hasDerivAt_powerSeries hM (coeffI_bound hα) u

private lemma hasDerivAt_seriesG1 {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    HasDerivAt (seriesG1 α) (seriesG2 α u) u := by
  have hM : 0 ≤ 1 / Real.Gamma (α + 1) :=
    div_nonneg zero_le_one (Real.Gamma_pos_of_pos (by linarith)).le
  have h := hasDerivAt_powerSeries hM (coeffI1_bound hα) u
  have hval : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (((n + 1 + 1 : ℕ) : ℝ) * coeffI α (n + 1 + 1)) * u ^ n) =
      seriesG2 α u := by
    dsimp [seriesG2]
  exact hval ▸ h

private lemma seriesG_pos {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) : 0 < seriesG α u := by
  have hsum : Summable (fun k : ℕ => coeffI α k * u ^ k) :=
    summable_powerSeries (coeffI_bound hα) u
  have h0 : 0 < coeffI α 0 * u ^ 0 := by
    simpa using coeffI_pos hα 0
  have hle : coeffI α 0 * u ^ 0 ≤ seriesG α u :=
    hsum.le_tsum 0 fun k _ => mul_nonneg (coeffI_pos hα k).le (pow_nonneg hu k)
  exact lt_of_lt_of_le h0 hle

private lemma seriesG_ode {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    u * seriesG2 α u + (α + 1) * seriesG1 α u = (1 / 4 : ℝ) * seriesG α u := by
  have hsumG : Summable (fun k : ℕ => coeffI α k * u ^ k) :=
    summable_powerSeries (coeffI_bound hα) u
  have hsumG1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * coeffI α (k + 1) * u ^ k) :=
    summable_powerSeries (coeffI1_bound hα) u
  have hsum_n : Summable (fun n : ℕ => (n : ℝ) * (((n + 1 : ℕ) : ℝ) * coeffI α (n + 1)) * u ^ n) := by
    have hEq : (fun n : ℕ => (n : ℝ) * (((n + 1 : ℕ) : ℝ) * coeffI α (n + 1)) * u ^ n) =
        fun n : ℕ => (1 / 4 : ℝ) * (coeffI α n * u ^ n) -
          (α + 1) * (((n + 1 : ℕ) : ℝ) * coeffI α (n + 1) * u ^ n) := by
      ext n
      rw [coeffI_succ_mul hα n]
      have hne : α + (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hEq]
    exact (hsumG.mul_left _).sub (hsumG1.mul_left _)
  have hmul_G2 : u * seriesG2 α u =
      ∑' n : ℕ, (n : ℝ) * (((n + 1 : ℕ) : ℝ) * coeffI α (n + 1)) * u ^ n := by
    rw [hsum_n.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    dsimp [seriesG2]
    rw [← tsum_mul_left]
    congr 1
    ext k
    push_cast
    ring
  rw [hmul_G2]
  dsimp [seriesG1, seriesG]
  rw [← tsum_mul_left, ← tsum_mul_left, ← hsum_n.tsum_add (hsumG1.mul_left (α + 1))]
  congr 1
  ext n
  rw [coeffI_succ_mul hα n]
  have hne : α + (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma besselI_eq_rpow_mul_seriesG {α x : ℝ} (hx : 0 < x) :
    besselI α x = (x / 2) ^ α * seriesG α (x ^ 2) := by
  dsimp [besselI, seriesG, coeffI]
  rw [← tsum_mul_left]
  congr 1
  ext k
  have hx2 : 0 < x / 2 := half_pos hx
  rw [Real.rpow_add hx2]
  have hpow : (x / 2) ^ (2 * (k : ℝ)) = (x ^ 2) ^ k / (4 : ℝ) ^ k := by
    have heq : (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.rpow_natCast, div_pow, pow_mul]
    have h2 : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [h2]
  rw [hpow]
  ring

private noncomputable def riccatiH (α u : ℝ) : ℝ :=
  α + 2 * u * seriesG1 α u / seriesG α u

private lemma hasDerivAt_riccatiH {α : ℝ} (hα : 0 ≤ α) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (riccatiH α)
      (((2 * seriesG1 α u + 2 * u * seriesG2 α u) * seriesG α u -
        2 * u * seriesG1 α u * seriesG1 α u) / (seriesG α u) ^ 2) u := by
  have hG_ne : seriesG α u ≠ 0 := ne_of_gt (seriesG_pos hα hu)
  have hnum : HasDerivAt (fun z : ℝ => 2 * z * seriesG1 α z)
      (2 * seriesG1 α u + 2 * u * seriesG2 α u) u := by
    have h1 : HasDerivAt (fun z : ℝ => 2 * z) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h2 : HasDerivAt (seriesG1 α) (seriesG2 α u) u := hasDerivAt_seriesG1 hα u
    exact h1.mul h2
  have hquot := hnum.div (hasDerivAt_seriesG hα u) hG_ne
  exact hquot.const_add α

private lemma riccatiH_ode {α : ℝ} (hα : 0 ≤ α) {u : ℝ} (hu : 0 ≤ u) :
    2 * u * deriv (riccatiH α) u = u + α ^ 2 - (riccatiH α u) ^ 2 := by
  rw [(hasDerivAt_riccatiH hα hu).deriv]
  have hG_ne : seriesG α u ≠ 0 := ne_of_gt (seriesG_pos hα hu)
  have hode := seriesG_ode hα u
  dsimp [riccatiH]
  field_simp
  linear_combination 4 * u * seriesG α u * hode

private lemma besselI_logDeriv_eq_riccatiH {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    x * deriv (besselI α) x / besselI α x = riccatiH α (x ^ 2) := by
  let F : ℝ → ℝ := fun y => (y / 2) ^ α * seriesG α (y ^ 2)
  have hEq : besselI α =ᶠ[𝓝 x] F := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact besselI_eq_rpow_mul_seriesG hy
  have h1 : HasDerivAt (fun y : ℝ => (y / 2) ^ α)
      (α * (x / 2) ^ (α - 1) * (1 / 2)) x := by
    have hdiv : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have hrpow : HasDerivAt (fun z : ℝ => z ^ α) (α * (x / 2) ^ (α - 1)) (x / 2) :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (half_pos hx)))
    simpa [Function.comp_def] using hrpow.comp x hdiv
  have h2 : HasDerivAt (fun y : ℝ => seriesG α (y ^ 2)) (seriesG1 α (x ^ 2) * (2 * x)) x := by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact (hasDerivAt_seriesG hα (x ^ 2)).comp x hsq
  have hF_deriv : HasDerivAt F
      ((α * (x / 2) ^ (α - 1) * (1 / 2)) * seriesG α (x ^ 2) +
        (x / 2) ^ α * (seriesG1 α (x ^ 2) * (2 * x))) x := h1.mul h2
  have hI_deriv : HasDerivAt (besselI α)
      ((α * (x / 2) ^ (α - 1) * (1 / 2)) * seriesG α (x ^ 2) +
        (x / 2) ^ α * (seriesG1 α (x ^ 2) * (2 * x))) x :=
    hF_deriv.congr_of_eventuallyEq hEq
  rw [hI_deriv.deriv, besselI_eq_rpow_mul_seriesG hx]
  have hx2_pos : 0 < x / 2 := half_pos hx
  have hrpow_pos : 0 < (x / 2) ^ α := Real.rpow_pos_of_pos hx2_pos α
  have hrpow_sub : (x / 2) ^ (α - 1) * (x / 2) = (x / 2) ^ α := by
    rw [← Real.rpow_add_one (ne_of_gt hx2_pos)]
    ring_nf
  have hG_pos : 0 < seriesG α (x ^ 2) := seriesG_pos hα (sq_nonneg x)
  have hG_ne : seriesG α (x ^ 2) ≠ 0 := ne_of_gt hG_pos
  have hrpow_ne : (x / 2) ^ α ≠ 0 := ne_of_gt hrpow_pos
  have hnum_eq : x * ((α * (x / 2) ^ (α - 1) * (1 / 2)) * seriesG α (x ^ 2) +
      (x / 2) ^ α * (seriesG1 α (x ^ 2) * (2 * x))) =
      (x / 2) ^ α * (α * seriesG α (x ^ 2) + 2 * x ^ 2 * seriesG1 α (x ^ 2)) := by
    calc x * ((α * (x / 2) ^ (α - 1) * (1 / 2)) * seriesG α (x ^ 2) +
          (x / 2) ^ α * (seriesG1 α (x ^ 2) * (2 * x)))
        = α * ((x / 2) ^ (α - 1) * (x / 2)) * seriesG α (x ^ 2) +
          (x / 2) ^ α * (2 * x ^ 2 * seriesG1 α (x ^ 2)) := by ring
      _ = α * (x / 2) ^ α * seriesG α (x ^ 2) +
          (x / 2) ^ α * (2 * x ^ 2 * seriesG1 α (x ^ 2)) := by rw [hrpow_sub]
      _ = (x / 2) ^ α * (α * seriesG α (x ^ 2) + 2 * x ^ 2 * seriesG1 α (x ^ 2)) := by ring
  rw [hnum_eq]
  dsimp [riccatiH]
  field_simp

private lemma besselI_logDeriv_strictMono {α β x : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hx : 0 < x) :
    deriv (besselI α) x / besselI α x < deriv (besselI β) x / besselI β x := by
  have hβ : 0 ≤ β := le_trans hα hαβ.le
  let D : ℝ → ℝ := fun u => riccatiH β u - riccatiH α u
  have hD_deriv : ∀ u : ℝ, 0 ≤ u → DifferentiableAt ℝ D u := fun u hu =>
    (hasDerivAt_riccatiH hβ hu).differentiableAt.sub (hasDerivAt_riccatiH hα hu).differentiableAt
  have hD_cont : ContinuousOn D (Set.Ici 0) := fun u hu =>
    (hD_deriv u hu).continuousAt.continuousWithinAt
  have hD0 : D 0 = β - α := by
    simp [D, riccatiH]
  have hD0_pos : 0 < D 0 := by linarith
  have hD_pos : ∀ u : ℝ, 0 < u → 0 < D u := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨u₁, hu₁_pos, hDu₁⟩
    have hcont0 : ContinuousAt D 0 := (hD_deriv 0 le_rfl).continuousAt
    have hev0 : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < D u := hcont0.eventually (Ioi_mem_nhds hD0_pos)
    rcases Metric.mem_nhds_iff.mp hev0 with ⟨δ, hδ_pos, hδ_sub⟩
    let δ' : ℝ := min (δ / 2) u₁
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) hu₁_pos
    have hpos_on : ∀ u : ℝ, 0 ≤ u → u < δ' → 0 < D u := by
      intro u hu0 huδ
      apply hδ_sub
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hu0]
      have : δ' ≤ δ / 2 := min_le_left _ _
      linarith
    let S : Set ℝ := Set.Ici δ' ∩ D ⁻¹' Set.Iic 0
    have hS_ne : S.Nonempty := ⟨u₁, Set.mem_Ici.mpr (min_le_right _ _), hDu₁⟩
    have hS_bdd : BddBelow S := ⟨δ', fun u hu => hu.1⟩
    have hS_closed : IsClosed S := by
      have h1 : IsClosed (Set.Ici δ') := isClosed_Ici
      have h2 : ContinuousOn D (Set.Ici δ') :=
        hD_cont.mono fun u hu => le_trans hδ'_pos.le hu
      exact h2.preimage_isClosed_of_isClosed h1 isClosed_Iic
    let u₀ : ℝ := sInf S
    have hu₀_mem : u₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hδ'_pos hu₀_mem.1
    have hD_pos_lt : ∀ u : ℝ, 0 < u → u < u₀ → 0 < D u := by
      intro u hu0 huu₀
      by_cases huδ : u < δ'
      · exact hpos_on u hu0.le huδ
      · push Not at huδ
        by_contra hle
        push Not at hle
        have : u₀ ≤ u := csInf_le hS_bdd ⟨huδ, hle⟩
        linarith
    have hDu₀_ge : 0 ≤ D u₀ := by
      have htend : Tendsto D (𝓝[<] u₀) (𝓝 (D u₀)) :=
        (hD_deriv u₀ hu₀_pos.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hu₀_pos] with u hu
      exact (hD_pos_lt u hu.1 hu.2).le
    have hDu₀_eq : D u₀ = 0 := le_antisymm hu₀_mem.2 hDu₀_ge
    have hderiv_le : deriv D u₀ ≤ 0 := by
      have hhd : HasDerivAt D (deriv D u₀) u₀ := (hD_deriv u₀ hu₀_pos.le).hasDerivAt
      have hslope : Tendsto (slope D u₀) (𝓝[<] u₀) (𝓝 (deriv D u₀)) := by
        have h1 := hasDerivAt_iff_tendsto_slope.mp hhd
        have h2 : 𝓝[<] u₀ ≤ 𝓝[≠] u₀ :=
          nhdsWithin_mono u₀ fun u hu => ne_of_lt hu
        exact h1.mono_left h2
      refine le_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsLT hu₀_pos] with u hu
      rw [slope_def_field]
      have hnum : 0 < D u - D u₀ := by rw [hDu₀_eq, sub_zero]; exact hD_pos_lt u hu.1 hu.2
      have hden : u - u₀ < 0 := sub_neg.mpr hu.2
      exact (div_neg_of_pos_of_neg hnum hden).le
    have hderiv_eq : deriv D u₀ = deriv (riccatiH β) u₀ - deriv (riccatiH α) u₀ :=
      deriv_sub (hasDerivAt_riccatiH hβ hu₀_pos.le).differentiableAt
        (hasDerivAt_riccatiH hα hu₀_pos.le).differentiableAt
    have hHeq : riccatiH β u₀ = riccatiH α u₀ := sub_eq_zero.mp hDu₀_eq
    have hode_diff : 2 * u₀ * deriv D u₀ = β ^ 2 - α ^ 2 := by
      rw [hderiv_eq, mul_sub, riccatiH_ode hβ hu₀_pos.le, riccatiH_ode hα hu₀_pos.le, hHeq]
      ring
    have hsq_pos : 0 < β ^ 2 - α ^ 2 := by nlinarith
    have hneg : 2 * u₀ * deriv D u₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hderiv_le
    linarith
  have hgt : riccatiH α (x ^ 2) < riccatiH β (x ^ 2) := by
    have := hD_pos (x ^ 2) (sq_pos_of_pos hx)
    dsimp [D] at this
    linarith
  rw [← besselI_logDeriv_eq_riccatiH hα hx, ← besselI_logDeriv_eq_riccatiH hβ hx] at hgt
  have h1 : x * (deriv (besselI α) x / besselI α x) < x * (deriv (besselI β) x / besselI β x) := by
    simpa [mul_div_assoc] using hgt
  exact lt_of_mul_lt_mul_left h1 hx.le

/-! ### Part 2: Monotonicity of `K'_α / K_α` via differentiation under the integral sign and
double-integral symmetrization -/

private lemma cosh_ge_sq_div_four {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 4 ≤ Real.cosh t := by
  have hexp : t ^ 2 / 2 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hcosh : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    have : 0 < Real.exp (-t) := Real.exp_pos (-t)
    linarith
  linarith

private lemma cosh_le_exp {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma besselK_dom_bound {α x₀ x t : ℝ} (hα : 0 ≤ α) (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (ht : 0 ≤ t) :
    Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (α * t) ≤
      Real.exp ((α + 2) ^ 2 / x₀) * Real.exp (-t) := by
  have hct_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hcat_pos : 0 < Real.cosh (α * t) := Real.cosh_pos (α * t)
  have h1 : Real.exp (-x * Real.cosh t) ≤ Real.exp (-x₀ * (t ^ 2 / 4)) := by
    apply Real.exp_le_exp.mpr
    have hc := cosh_ge_sq_div_four ht
    nlinarith
  have h2 : Real.cosh t ≤ Real.exp t := cosh_le_exp ht
  have h3 : Real.cosh (α * t) ≤ Real.exp (α * t) := cosh_le_exp (mul_nonneg hα ht)
  have hprod : Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (α * t) ≤
      Real.exp (-x₀ * (t ^ 2 / 4) + t + α * t) := by
    rw [Real.exp_add, Real.exp_add]
    have h12 : Real.exp (-x * Real.cosh t) * Real.cosh t ≤
        Real.exp (-x₀ * (t ^ 2 / 4)) * Real.exp t :=
      mul_le_mul h1 h2 hct_pos.le (Real.exp_pos _).le
    exact mul_le_mul h12 h3 hcat_pos.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  refine le_trans hprod ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (x₀ * t - 2 * (α + 2)) ^ 2 / (4 * x₀) := by positivity
  have halg : (α + 2) ^ 2 / x₀ + -t - (-x₀ * (t ^ 2 / 4) + t + α * t) =
      (x₀ * t - 2 * (α + 2)) ^ 2 / (4 * x₀) := by
    field_simp
    ring
  linarith

private lemma integrableOn_dom_exp (C : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp C * Real.exp (-t)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp ((-1 : ℝ) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
    simpa [neg_one_mul] using h1
  exact h2.const_mul (Real.exp C)

private lemma integrableOn_besselK_integrand {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (α * t)) (Set.Ioi 0) := by
  refine (integrableOn_dom_exp ((α + 2) ^ 2 / x)).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-x * Real.cosh t) * Real.cosh (α * t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]
    have h1 : Real.exp (-x * Real.cosh t) * Real.cosh (α * t) ≤
        Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (α * t) := by
      have hc1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
      have hp : 0 ≤ Real.exp (-x * Real.cosh t) * Real.cosh (α * t) :=
        mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
      nlinarith
    exact le_trans h1 (besselK_dom_bound hα hx le_rfl ht0)

private lemma integrableOn_besselK_deriv_integrand {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (α * t))
      (Set.Ioi 0) := by
  refine (integrableOn_dom_exp ((α + 2) ^ 2 / x)).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (α * t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) (Real.cosh_pos _).le)]
    exact besselK_dom_bound hα hx le_rfl ht0

private lemma besselK_pos {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) : 0 < besselK α x := by
  have hint := integrableOn_besselK_integrand hα hx
  let c : ℝ := Real.exp (-x * Real.cosh 2)
  have hc_pos : 0 < c := Real.exp_pos _
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun t ht => lt_of_lt_of_le zero_lt_one ht.1
  have hle1 : ∫ _t in Set.Icc (1 : ℝ) 2, c ≤
      ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-x * Real.cosh t) * Real.cosh (α * t) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Icc fun t ht => ?_
    have hct : Real.cosh t ≤ Real.cosh 2 := by
      have : |t| ≤ |2| := by
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact ht.2
      exact Real.cosh_le_cosh.mpr this
    have hexp : c ≤ Real.exp (-x * Real.cosh t) := Real.exp_le_exp.mpr (by nlinarith)
    have hca : 1 ≤ Real.cosh (α * t) := Real.one_le_cosh _
    nlinarith
  have hle2 : ∫ t in Set.Icc (1 : ℝ) 2, Real.exp (-x * Real.cosh t) * Real.cosh (α * t) ≤
      besselK α x := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall hsub)
    exact Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  have hval : ∫ _t in Set.Icc (1 : ℝ) 2, c = c := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    norm_num
  linarith

private lemma hasDerivAt_besselK {α x : ℝ} (hα : 0 ≤ α) (hx : 0 < x) :
    HasDerivAt (besselK α)
      (-(∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (α * t)))
      x := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun y t => Real.exp (-y * Real.cosh t) * Real.cosh (α * t)
  let F' : ℝ → ℝ → ℝ := fun y t => -(Real.exp (-y * Real.cosh t) * Real.cosh t * Real.cosh (α * t))
  let bound : ℝ → ℝ := fun t => Real.exp ((α + 2) ^ 2 / (x / 2)) * Real.exp (-t)
  have hs : Metric.ball x (x / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hx)
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y =>
      (by fun_prop : Continuous fun t : ℝ => F y t).aestronglyMeasurable
  have hF_int : Integrable (F x) μ := integrableOn_besselK_integrand hα hx
  have hF'_meas : AEStronglyMeasurable (F' x) μ :=
    (by fun_prop : Continuous fun t : ℝ => F' x t).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x (x / 2), ‖F' y t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    have hy_gt : x / 2 < y := by
      have : |y - x| < x / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
      linarith [(abs_lt.mp this).1]
    have hnn : 0 ≤ Real.exp (-y * Real.cosh t) * Real.cosh t * Real.cosh (α * t) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le) (Real.cosh_pos _).le
    dsimp [F', bound]
    rw [abs_neg, abs_of_nonneg hnn]
    exact besselK_dom_bound hα (half_pos hx) hy_gt.le ht.le
  have hbound_int : Integrable bound μ := integrableOn_dom_exp ((α + 2) ^ 2 / (x / 2))
  have h_diff : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x (x / 2), HasDerivAt (F · t) (F' y t) y := by
    refine Eventually.of_forall fun t y _ => ?_
    have hlin : HasDerivAt (fun z : ℝ => -z * Real.cosh t) (-Real.cosh t) y := by
      simpa using (hasDerivAt_id y).neg.mul_const (Real.cosh t)
    have hexp := hlin.exp
    have hmul := hexp.mul_const (Real.cosh (α * t))
    have heq : F' y t = Real.exp (-y * Real.cosh t) * -Real.cosh t * Real.cosh (α * t) := by
      dsimp [F']
      ring
    rw [heq]
    exact hmul
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hneg : ∫ a, F' x a ∂μ =
      -(∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (α * t)) := by
    dsimp [F', μ]
    exact integral_neg _
  rw [hneg] at hres
  exact hres

private lemma cosh_kernel_pos {α β t s : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hs : 0 < s) (hst : s < t) :
    0 < (Real.cosh t - Real.cosh s) *
      (Real.cosh (β * t) * Real.cosh (α * s) - Real.cosh (α * t) * Real.cosh (β * s)) := by
  have h1 : Real.cosh s < Real.cosh t := by
    rw [Real.cosh_lt_cosh, abs_of_pos hs, abs_of_pos (lt_trans hs hst)]
    exact hst
  have h2 : 0 < Real.cosh (β * t) * Real.cosh (α * s) -
      Real.cosh (α * t) * Real.cosh (β * s) := by
    have hprod : ∀ a b : ℝ, 2 * (Real.cosh a * Real.cosh b) =
        Real.cosh (a + b) + Real.cosh (a - b) := by
      intro a b
      simp only [Real.cosh_eq, Real.exp_add, Real.exp_sub, Real.exp_neg]
      have ha : Real.exp a ≠ 0 := ne_of_gt (Real.exp_pos a)
      have hb : Real.exp b ≠ 0 := ne_of_gt (Real.exp_pos b)
      field_simp
      ring
    have hsum_lt : Real.cosh (α * t + β * s) < Real.cosh (β * t + α * s) := by
      rw [Real.cosh_lt_cosh]
      have hl : 0 ≤ α * t + β * s := by nlinarith
      have hr : 0 ≤ β * t + α * s := by nlinarith
      rw [abs_of_nonneg hl, abs_of_nonneg hr]
      nlinarith
    have hdiff_lt : Real.cosh (α * t - β * s) < Real.cosh (β * t - α * s) := by
      rw [Real.cosh_lt_cosh]
      have hsq : (α * t - β * s) ^ 2 < (β * t - α * s) ^ 2 := by
        have : (β * t - α * s) ^ 2 - (α * t - β * s) ^ 2 = (β ^ 2 - α ^ 2) * (t ^ 2 - s ^ 2) := by
          ring
        have hba : 0 < β ^ 2 - α ^ 2 := by nlinarith
        have hts : 0 < t ^ 2 - s ^ 2 := by nlinarith
        nlinarith
      nlinarith [sq_abs (α * t - β * s), sq_abs (β * t - α * s),
        abs_nonneg (α * t - β * s), abs_nonneg (β * t - α * s)]
    have h2eq : 2 * (Real.cosh (β * t) * Real.cosh (α * s) -
        Real.cosh (α * t) * Real.cosh (β * s)) =
        (Real.cosh (β * t + α * s) - Real.cosh (α * t + β * s)) +
        (Real.cosh (β * t - α * s) - Real.cosh (α * t - β * s)) := by
      have hA := hprod (β * t) (α * s)
      have hB := hprod (α * t) (β * s)
      linarith
    linarith
  exact mul_pos (sub_pos.mpr h1) h2

private lemma besselK_logDeriv_strictAnti {α β x : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hx : 0 < x) :
    deriv (besselK β) x / besselK β x < deriv (besselK α) x / besselK α x := by
  have hβ : 0 ≤ β := le_trans hα hαβ.le
  have hKα_pos : 0 < besselK α x := besselK_pos hα hx
  have hKβ_pos : 0 < besselK β x := besselK_pos hβ hx
  rw [div_lt_div_iff₀ hKβ_pos hKα_pos]
  rw [(hasDerivAt_besselK hα hx).deriv, (hasDerivAt_besselK hβ hx).deriv]
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let A₁ : ℝ → ℝ := fun t => Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (β * t)
  let B₁ : ℝ → ℝ := fun s => Real.exp (-x * Real.cosh s) * Real.cosh (α * s)
  let A₂ : ℝ → ℝ := fun t => Real.exp (-x * Real.cosh t) * Real.cosh t * Real.cosh (α * t)
  let B₂ : ℝ → ℝ := fun s => Real.exp (-x * Real.cosh s) * Real.cosh (β * s)
  have hA₁ : Integrable A₁ μ := integrableOn_besselK_deriv_integrand hβ hx
  have hB₁ : Integrable B₁ μ := integrableOn_besselK_integrand hα hx
  have hA₂ : Integrable A₂ μ := integrableOn_besselK_deriv_integrand hα hx
  have hB₂ : Integrable B₂ μ := integrableOn_besselK_integrand hβ hx
  let F : ℝ → ℝ → ℝ := fun t s => A₁ t * B₁ s - A₂ t * B₂ s
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) :=
    (hA₁.mul_prod hB₁).sub (hA₂.mul_prod hB₂)
  have hF_swap_int : Integrable (Function.uncurry fun t s => F s t) (μ.prod μ) :=
    ((hB₁.mul_prod hA₁).sub (hB₂.mul_prod hA₂)).congr <|
      Eventually.of_forall fun p => by dsimp [Function.uncurry, F]; ring
  have hdiff_eq : (∫ t, A₁ t ∂μ) * (∫ s, B₁ s ∂μ) - (∫ t, A₂ t ∂μ) * (∫ s, B₂ s ∂μ) =
      ∫ p, F p.1 p.2 ∂(μ.prod μ) := by
    have h1 := integral_prod_mul (μ := μ) (ν := μ) A₁ B₁
    have h2 := integral_prod_mul (μ := μ) (ν := μ) A₂ B₂
    rw [← h1, ← h2, ← integral_sub (hA₁.mul_prod hB₁) (hA₂.mul_prod hB₂)]
  have hdiff_swap_eq : (∫ t, A₁ t ∂μ) * (∫ s, B₁ s ∂μ) - (∫ t, A₂ t ∂μ) * (∫ s, B₂ s ∂μ) =
      ∫ p, F p.2 p.1 ∂(μ.prod μ) := by
    have h1 := integral_prod_mul (μ := μ) (ν := μ) B₁ A₁
    have h2 := integral_prod_mul (μ := μ) (ν := μ) B₂ A₂
    rw [mul_comm (∫ t, A₁ t ∂μ), mul_comm (∫ t, A₂ t ∂μ), ← h1, ← h2,
      ← integral_sub (hB₁.mul_prod hA₁) (hB₂.mul_prod hA₂)]
    congr 1
    ext p
    dsimp [F]
    ring
  let G : ℝ × ℝ → ℝ := fun p => F p.1 p.2 + F p.2 p.1
  have hG_int : Integrable G (μ.prod μ) := hF_int.add hF_swap_int
  have htwo_eq : 2 * ((∫ t, A₁ t ∂μ) * (∫ s, B₁ s ∂μ) - (∫ t, A₂ t ∂μ) * (∫ s, B₂ s ∂μ)) =
      ∫ p, G p ∂(μ.prod μ) := by
    calc 2 * ((∫ t, A₁ t ∂μ) * (∫ s, B₁ s ∂μ) - (∫ t, A₂ t ∂μ) * (∫ s, B₂ s ∂μ))
        = (∫ p, F p.1 p.2 ∂(μ.prod μ)) + (∫ p, F p.2 p.1 ∂(μ.prod μ)) := by
          rw [← hdiff_eq, ← hdiff_swap_eq]; ring
      _ = ∫ p, G p ∂(μ.prod μ) := (integral_add hF_int hF_swap_int).symm
  have hG_eq : ∀ p : ℝ × ℝ, G p =
      Real.exp (-x * (Real.cosh p.1 + Real.cosh p.2)) *
      ((Real.cosh p.1 - Real.cosh p.2) *
        (Real.cosh (β * p.1) * Real.cosh (α * p.2) -
         Real.cosh (α * p.1) * Real.cosh (β * p.2))) := by
    intro p
    dsimp [G, F, A₁, B₁, A₂, B₂]
    have hexp : Real.exp (-x * (Real.cosh p.1 + Real.cosh p.2)) =
        Real.exp (-x * Real.cosh p.1) * Real.exp (-x * Real.cosh p.2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hG_pos_of_lt : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < p.1 → 0 < G p := by
    intro p hp2 hlt
    rw [hG_eq p]
    exact mul_pos (Real.exp_pos _) (cosh_kernel_pos hα hαβ hp2 hlt)
  have hG_nonneg_ae : ∀ᵐ p ∂(μ.prod μ), 0 ≤ G p := by
    have hprod_mem : ∀ᵐ p ∂(μ.prod μ), p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hprod_mem] with p hp
    rcases hp with ⟨hp1, hp2⟩
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · have hswap : G p = G (p.2, p.1) := by dsimp [G]; ring
      rw [hswap]
      exact (hG_pos_of_lt (p.2, p.1) hp1 hlt).le
    · rw [hG_eq p, heq, sub_self, zero_mul, mul_zero]
    · exact (hG_pos_of_lt p hp2 hgt).le
  let K : Set (ℝ × ℝ) := Set.Icc (3 : ℝ) 4 ×ˢ Set.Icc (1 : ℝ) 2
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_nonempty : K.Nonempty := ⟨(3, 1), by norm_num, by norm_num⟩
  have hG_cont : Continuous G := by
    have hG_fun : G = fun p : ℝ × ℝ =>
        Real.exp (-x * (Real.cosh p.1 + Real.cosh p.2)) *
        ((Real.cosh p.1 - Real.cosh p.2) *
          (Real.cosh (β * p.1) * Real.cosh (α * p.2) -
           Real.cosh (α * p.1) * Real.cosh (β * p.2))) := funext hG_eq
    rw [hG_fun]
    fun_prop
  rcases hK_compact.exists_isMinOn hK_nonempty hG_cont.continuousOn with ⟨p₀, hp₀K, hp₀_min⟩
  have hc_pos : 0 < G p₀ := by
    rcases hp₀K with ⟨⟨h3, _⟩, ⟨h1, h2⟩⟩
    exact hG_pos_of_lt p₀ (by linarith) (by linarith)
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hK_sub : K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    rintro ⟨t, s⟩ ⟨⟨ht, _⟩, ⟨hs, _⟩⟩
    exact ⟨show (0 : ℝ) < t by dsimp at ht; linarith, show (0 : ℝ) < s by dsimp at hs; linarith⟩
  have hK_vol : (μ.prod μ) K = 1 := by
    rw [Measure.prod_restrict, Measure.restrict_apply hK_meas, Set.inter_eq_left.mpr hK_sub]
    dsimp [K]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hK_int_const : IntegrableOn (fun _ : ℝ × ℝ => G p₀) K (μ.prod μ) :=
    integrableOn_const (by rw [hK_vol]; exact ENNReal.one_ne_top)
  have hle1 : ∫ _p in K, G p₀ ∂(μ.prod μ) ≤ ∫ p in K, G p ∂(μ.prod μ) :=
    setIntegral_mono_on hK_int_const hG_int.integrableOn hK_meas fun p hp => hp₀_min hp
  have hle2 : ∫ p in K, G p ∂(μ.prod μ) ≤ ∫ p, G p ∂(μ.prod μ) :=
    setIntegral_le_integral hG_int hG_nonneg_ae
  have hconst_val : ∫ _p in K, G p₀ ∂(μ.prod μ) = G p₀ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hK_vol, ENNReal.toReal_one, one_mul]
  have hG_int_pos : 0 < ∫ p, G p ∂(μ.prod μ) := by linarith
  have hmain_pos : 0 < (∫ t, A₁ t ∂μ) * (∫ s, B₁ s ∂μ) -
      (∫ t, A₂ t ∂μ) * (∫ s, B₂ s ∂μ) := by linarith
  change (-(∫ t, A₁ t ∂μ)) * (∫ s, B₁ s ∂μ) < (-(∫ t, A₂ t ∂μ)) * (∫ s, B₂ s ∂μ)
  linarith

end OMA.S_mo_54206.Proof

theorem OMA.solution : type_of% @OMA.S_mo_54206.main := by
  intro α β x hα hαβ hx
  exact ⟨OMA.S_mo_54206.Proof.besselI_logDeriv_strictMono hα hαβ hx,
    OMA.S_mo_54206.Proof.besselK_logDeriv_strictAnti hα hαβ hx⟩
