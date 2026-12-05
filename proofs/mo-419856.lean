import OMAStatements.S_mo_419856
import Mathlib

/-!
# Proof of MathOverflow 419856 — Concentration bound on additive functions with constraints

Source: https://mathoverflow.net/questions/419856
Credit: @Andyi955

We prove the theorem with explicit universal constants `c₂ = 2` and `c₃ = 10` using the
Boucheron–Lugosi–Massart entropy method for self-bounding functions:

1. Push forward the independent `[0, 1]`-valued random variables `X_1, ..., X_n` to the product
   measure `Measure.pi (fun i => μ.map (X i))` on `Fin n → ℝ`, and replace each coordinate by its
   clamp onto `[0, 1]` so the function is globally measurable, bounded, and self-bounding.
2. Prove 2-variable and `n`-variable entropy tensorization on `Measure.pi` directly from
   Fubini's theorem and `log u ≤ u - 1`.
3. Prove the 1-variable modified logarithmic Sobolev inequality
   `Ent(e^{λ h}) ≤ E[e^{λ h} φ(-λ (h - h₀))]` with `φ(u) = e^u - u - 1`, and apply convexity of
   `exp` together with the self-bounding property `∑ (f - f_i) ≤ f` to obtain
   `(1 - e^{-λ}) Ψ'(λ) ≤ Ψ(λ)` for `Ψ(λ) = log E[e^{λ f}]`.
4. By the Herbst argument on `Ψ(λ) / (e^λ - 1)`, deduce `log E[e^{λ f}] ≤ (e^λ - 1) E[f]` for all
   `λ ∈ ℝ`, yielding upper and lower Chernoff bounds at `λ = 2 / 5` and `λ = -1 / 2`.
-/

namespace OMA.P_mo_419856

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Elementary real inequalities -/

private noncomputable def phi (u : ℝ) : ℝ :=
  Real.exp u - u - 1

private lemma phi_nonneg (u : ℝ) : 0 ≤ phi u := by
  unfold phi
  linarith [Real.add_one_le_exp u]

private lemma phi_mul_le (lam d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    phi (-lam * d) ≤ d * phi (-lam) := by
  unfold phi
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-lam))
    (sub_nonneg.mpr hd1) hd0 (sub_add_cancel 1 d)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have h1 : d * -lam = -lam * d := by ring
  rw [h1] at hconv
  linarith

private lemma exp_two_fifths_bound : Real.exp (2 / 5 : ℝ) - 1 - 3 / 2 * (2 / 5) ≤ -1 / 10 := by
  have hexp : Real.exp 1 < 2.72 := by
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp (2 : ℝ) < (3 / 2 : ℝ) ^ (5 : ℕ) := by
    have hpow : Real.exp (2 : ℝ) = (Real.exp 1) ^ (2 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hsq : (Real.exp 1) ^ (2 : ℕ) < (2.72 : ℝ) ^ (2 : ℕ) := by nlinarith
    norm_num at hsq ⊢
    linarith
  have hle : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
    by_contra hlt
    push Not at hlt
    have h5 : (3 / 2 : ℝ) ^ (5 : ℕ) < (Real.exp (2 / 5 : ℝ)) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have heq : (Real.exp (2 / 5 : ℝ)) ^ (5 : ℕ) = Real.exp (2 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  linarith

private lemma exp_neg_half_bound : Real.exp (-1 / 2 : ℝ) - 1 - 1 / 2 * (-1 / 2) ≤ -1 / 10 := by
  have hexp : (2.71 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hle : Real.exp (-1 / 2 : ℝ) ≤ 13 / 20 := by
    by_contra hlt
    push Not at hlt
    have hsq : (13 / 20 : ℝ) ^ (2 : ℕ) < (Real.exp (-1 / 2 : ℝ)) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have heq : (Real.exp (-1 / 2 : ℝ)) ^ (2 : ℕ) = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      norm_num
    rw [heq] at hsq
    have hinv : (Real.exp 1)⁻¹ < (2.71 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by positivity) hexp
    norm_num at hsq hinv
    linarith
  linarith

private lemma abs_log_le_of_Icc {c C y : ℝ} (hc : 0 < c) (hlo : c ≤ y) (hhi : y ≤ C) :
    |Real.log y| ≤ max |Real.log c| |Real.log C| := by
  have hy : 0 < y := lt_of_lt_of_le hc hlo
  have h1 : Real.log c ≤ Real.log y := Real.log_le_log hc hlo
  have h2 : Real.log y ≤ Real.log C := Real.log_le_log hy hhi
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log c)
    linarith [le_max_left |Real.log c| |Real.log C|]
  · have := le_abs_self (Real.log C)
    linarith [le_max_right |Real.log c| |Real.log C|]

/-! ### Entropy and integrability helpers -/

private noncomputable def ent {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) : ℝ :=
  ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ)

private lemma measurable_integral_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] {g : α × β → ℝ} (hg : Measurable g) :
    Measurable (fun x => ∫ y, g (x, y) ∂ν) :=
  (StronglyMeasurable.integral_prod_right (f := fun x y => g (x, y)) hg.stronglyMeasurable).measurable

private lemma measurable_integral_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] {g : α × β → ℝ} (hg : Measurable g) :
    Measurable (fun y => ∫ x, g (x, y) ∂μ) :=
  (StronglyMeasurable.integral_prod_left (f := fun x y => g (x, y)) hg.stronglyMeasurable).measurable

private lemma integrable_of_measurable_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hB x)

private lemma integrable_of_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} {c C : ℝ} (hg : Measurable g) (hc : 0 < c)
    (hlo : ∀ x, c ≤ g x) (hhi : ∀ x, g x ≤ C) : Integrable g μ :=
  integrable_of_measurable_bounded μ hg (B := C) fun x => by
    rw [abs_of_nonneg (le_trans hc.le (hlo x))]
    exact hhi x

private lemma integrable_mul_log_of_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} {c C : ℝ} (hg : Measurable g) (hc : 0 < c)
    (hlo : ∀ x, c ≤ g x) (hhi : ∀ x, g x ≤ C) : Integrable (fun x => g x * Real.log (g x)) μ :=
  integrable_of_measurable_bounded μ (hg.mul (Real.measurable_log.comp hg))
    (B := C * max |Real.log c| |Real.log C|) fun x => by
      rw [abs_mul, abs_of_nonneg (le_trans hc.le (hlo x))]
      exact mul_le_mul (hhi x) (abs_log_le_of_Icc hc (hlo x) (hhi x)) (abs_nonneg _)
        (le_trans hc.le (le_trans (hlo x) (hhi x)))

private lemma integral_ge_of_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} {c : ℝ} (hg : Integrable g μ) (hlo : ∀ x, c ≤ g x) :
    c ≤ ∫ x, g x ∂μ := by
  have hconst : ∫ _ : α, c ∂μ = c := by simp
  rw [← hconst]
  exact integral_mono (integrable_const c) hg hlo

private lemma integral_le_of_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} {C : ℝ} (hg : Integrable g μ) (hhi : ∀ x, g x ≤ C) :
    ∫ x, g x ∂μ ≤ C := by
  have hconst : ∫ _ : α, C ∂μ = C := by simp
  rw [← hconst]
  exact integral_mono hg (integrable_const C) hhi

private lemma abs_ent_le_of_bounds {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ)
    [IsProbabilityMeasure ρ] {h : γ → ℝ} {c C : ℝ} (hh : Measurable h) (hc : 0 < c)
    (hlo : ∀ u, c ≤ h u) (hhi : ∀ u, h u ≤ C) :
    |ent ρ h| ≤ 2 * (C * max |Real.log c| |Real.log C|) := by
  have hint := integrable_of_bounds ρ hh hc hlo hhi
  have hI1 := integral_ge_of_bound ρ hint hlo
  have hI2 := integral_le_of_bound ρ hint hhi
  have hC_pos : 0 < C := lt_of_lt_of_le hc (le_trans hI1 hI2)
  set L : ℝ := max |Real.log c| |Real.log C|
  have ha1 : |∫ u, h u * Real.log (h u) ∂ρ| ≤ C * L := by
    calc |∫ u, h u * Real.log (h u) ∂ρ|
        ≤ ∫ u, |h u * Real.log (h u)| ∂ρ := abs_integral_le_integral_abs
      _ ≤ C * L := integral_le_of_bound ρ
          (integrable_mul_log_of_bounds ρ hh hc hlo hhi).abs fun u => by
            rw [abs_mul, abs_of_nonneg (le_trans hc.le (hlo u))]
            exact mul_le_mul (hhi u) (abs_log_le_of_Icc hc (hlo u) (hhi u)) (abs_nonneg _) hC_pos.le
  have ha2 : |(∫ u, h u ∂ρ) * Real.log (∫ u, h u ∂ρ)| ≤ C * L := by
    rw [abs_mul, abs_of_nonneg (le_trans hc.le hI1)]
    exact mul_le_mul hI2 (abs_log_le_of_Icc hc hI1 hI2) (abs_nonneg _) hC_pos.le
  unfold ent
  linarith [abs_sub (∫ u, h u * Real.log (h u) ∂ρ) ((∫ u, h u ∂ρ) * Real.log (∫ u, h u ∂ρ))]

private lemma integrable_ent_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    {g : α × β → ℝ} {c C : ℝ} (hg : Measurable g) (hc : 0 < c)
    (hlo : ∀ p, c ≤ g p) (hhi : ∀ p, g p ≤ C) :
    Integrable (fun x => ent ν (fun y => g (x, y))) μ := by
  have hm1 : Measurable (fun x => ∫ y, g (x, y) ∂ν) := measurable_integral_prod_right ν hg
  have hm2 : Measurable (fun x => ∫ y, g (x, y) * Real.log (g (x, y)) ∂ν) :=
    measurable_integral_prod_right ν (hg.mul (Real.measurable_log.comp hg))
  exact integrable_of_measurable_bounded μ (hm2.sub (hm1.mul (Real.measurable_log.comp hm1)))
    (B := 2 * (C * max |Real.log c| |Real.log C|)) fun x =>
      abs_ent_le_of_bounds ν (hg.comp (measurable_const.prodMk measurable_id)) hc
        (fun y => hlo (x, y)) (fun y => hhi (x, y))

private lemma integrable_integral_prod_right_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    {g : α × β → ℝ} {B : ℝ} (hg : Measurable g) (hB : ∀ p, |g p| ≤ B) :
    Integrable (fun x => ∫ y, g (x, y) ∂ν) μ :=
  integrable_of_measurable_bounded μ (measurable_integral_prod_right ν hg) (B := B) fun x => by
    calc |∫ y, g (x, y) ∂ν|
        ≤ ∫ y, |g (x, y)| ∂ν := abs_integral_le_integral_abs
      _ ≤ B := integral_le_of_bound ν
          (integrable_of_measurable_bounded ν (hg.comp (measurable_const.prodMk measurable_id))
            (fun y => hB (x, y))).abs (fun y => hB (x, y))

/-! ### 2-variable entropy tensorization -/

private lemma ent_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    {g : α × β → ℝ} {c C : ℝ} (hg : Measurable g) (hc : 0 < c)
    (hlo : ∀ p, c ≤ g p) (hhi : ∀ p, g p ≤ C) :
    ent (μ.prod ν) g ≤
      (∫ y, ent μ (fun x => g (x, y)) ∂ν) + (∫ x, ent ν (fun y => g (x, y)) ∂μ) := by
  set g₁ : α → ℝ := fun x => ∫ y, g (x, y) ∂ν
  set g₂ : β → ℝ := fun y => ∫ x, g (x, y) ∂μ
  set G : ℝ := ∫ p, g p ∂(μ.prod ν)
  have hg_int : Integrable g (μ.prod ν) := integrable_of_bounds (μ.prod ν) hg hc hlo hhi
  have hglg_int : Integrable (fun p => g p * Real.log (g p)) (μ.prod ν) :=
    integrable_mul_log_of_bounds (μ.prod ν) hg hc hlo hhi
  have hg₁_meas : Measurable g₁ := measurable_integral_prod_right ν hg
  have hg₂_meas : Measurable g₂ := measurable_integral_prod_left μ hg
  have hg₁_lo : ∀ x, c ≤ g₁ x := fun x =>
    integral_ge_of_bound ν
      (integrable_of_bounds ν (hg.comp (measurable_const.prodMk measurable_id)) hc
        (fun y => hlo (x, y)) (fun y => hhi (x, y)))
      (fun y => hlo (x, y))
  have hg₁_hi : ∀ x, g₁ x ≤ C := fun x =>
    integral_le_of_bound ν
      (integrable_of_bounds ν (hg.comp (measurable_const.prodMk measurable_id)) hc
        (fun y => hlo (x, y)) (fun y => hhi (x, y)))
      (fun y => hhi (x, y))
  have hg₂_lo : ∀ y, c ≤ g₂ y := fun y =>
    integral_ge_of_bound μ
      (integrable_of_bounds μ (hg.comp (measurable_id.prodMk measurable_const)) hc
        (fun x => hlo (x, y)) (fun x => hhi (x, y)))
      (fun x => hlo (x, y))
  have hg₂_hi : ∀ y, g₂ y ≤ C := fun y =>
    integral_le_of_bound μ
      (integrable_of_bounds μ (hg.comp (measurable_id.prodMk measurable_const)) hc
        (fun x => hlo (x, y)) (fun x => hhi (x, y)))
      (fun x => hhi (x, y))
  have hG_lo : c ≤ G := integral_ge_of_bound (μ.prod ν) hg_int hlo
  have hG_pos : 0 < G := lt_of_lt_of_le hc hG_lo
  have hG_eq₁ : ∫ x, g₁ x ∂μ = G := (integral_prod g hg_int).symm
  have hG_eq₂ : ∫ y, g₂ y ∂ν = G := (integral_prod_symm g hg_int).symm
  have hC_pos : 0 < C := lt_of_lt_of_le hc (le_trans hG_lo (integral_le_of_bound (μ.prod ν) hg_int hhi))
  set L : ℝ := max |Real.log c| |Real.log C|
  -- Integrability of the pieces on μ.prod ν
  have h1_int : Integrable (fun p : α × β => g p * Real.log (g₁ p.1)) (μ.prod ν) :=
    integrable_of_measurable_bounded (μ.prod ν)
      (hg.mul ((Real.measurable_log.comp hg₁_meas).comp measurable_fst))
      (B := C * L) fun p => by
        rw [abs_mul, abs_of_nonneg (le_trans hc.le (hlo p))]
        exact mul_le_mul (hhi p) (abs_log_le_of_Icc hc (hg₁_lo p.1) (hg₁_hi p.1))
          (abs_nonneg _) hC_pos.le
  have h2_int : Integrable (fun p : α × β => g p * Real.log (g₂ p.2)) (μ.prod ν) :=
    integrable_of_measurable_bounded (μ.prod ν)
      (hg.mul ((Real.measurable_log.comp hg₂_meas).comp measurable_snd))
      (B := C * L) fun p => by
        rw [abs_mul, abs_of_nonneg (le_trans hc.le (hlo p))]
        exact mul_le_mul (hhi p) (abs_log_le_of_Icc hc (hg₂_lo p.2) (hg₂_hi p.2))
          (abs_nonneg _) hC_pos.le
  have h3_int : Integrable (fun p : α × β => g p * Real.log G) (μ.prod ν) :=
    hg_int.mul_const (Real.log G)
  have hprod_int : Integrable (fun p : α × β => g₁ p.1 * g₂ p.2 / G) (μ.prod ν) :=
    integrable_of_measurable_bounded (μ.prod ν)
      (((hg₁_meas.comp measurable_fst).mul (hg₂_meas.comp measurable_snd)).div_const G)
      (B := C * C / G) fun p => by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (le_trans hc.le (hg₁_lo p.1)) (le_trans hc.le (hg₂_lo p.2))) hG_pos.le)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hg₁_hi p.1) (hg₂_hi p.2) (le_trans hc.le (hg₂_lo p.2)) hC_pos.le) hG_pos.le
  -- Pointwise inequality via log u ≤ u - 1
  have hpt : ∀ p : α × β,
      g p * Real.log (g₁ p.1) + g p * Real.log (g₂ p.2) - g p * Real.log G - g p * Real.log (g p) ≤
        g₁ p.1 * g₂ p.2 / G - g p := by
    intro p
    have hgp : 0 < g p := lt_of_lt_of_le hc (hlo p)
    have hg1p : 0 < g₁ p.1 := lt_of_lt_of_le hc (hg₁_lo p.1)
    have hg2p : 0 < g₂ p.2 := lt_of_lt_of_le hc (hg₂_lo p.2)
    have hu : 0 < g₁ p.1 * g₂ p.2 / (G * g p) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hu
    have hlog_eq : Real.log (g₁ p.1 * g₂ p.2 / (G * g p)) =
        Real.log (g₁ p.1) + Real.log (g₂ p.2) - Real.log G - Real.log (g p) := by
      rw [Real.log_div (mul_pos hg1p hg2p).ne' (mul_pos hG_pos hgp).ne',
        Real.log_mul hg1p.ne' hg2p.ne', Real.log_mul hG_pos.ne' hgp.ne']
      ring
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hgp.le
    have hrhs : g p * (g₁ p.1 * g₂ p.2 / (G * g p) - 1) = g₁ p.1 * g₂ p.2 / G - g p := by
      field_simp [hgp.ne', hG_pos.ne']
    linarith
  -- Integrate the pointwise inequality over μ.prod ν
  have h12_int : Integrable (fun p : α × β => g p * Real.log (g₁ p.1) + g p * Real.log (g₂ p.2)) (μ.prod ν) :=
    h1_int.add h2_int
  have h123_int : Integrable
      (fun p : α × β => g p * Real.log (g₁ p.1) + g p * Real.log (g₂ p.2) - g p * Real.log G) (μ.prod ν) :=
    h12_int.sub h3_int
  have hint_le :
      ∫ p, (g p * Real.log (g₁ p.1) + g p * Real.log (g₂ p.2) - g p * Real.log G - g p * Real.log (g p)) ∂(μ.prod ν) ≤
        ∫ p, (g₁ p.1 * g₂ p.2 / G - g p) ∂(μ.prod ν) :=
    integral_mono (h123_int.sub hglg_int) (hprod_int.sub hg_int) hpt
  -- Compute the RHS integral = 0
  have hrhs_zero : ∫ p, (g₁ p.1 * g₂ p.2 / G - g p) ∂(μ.prod ν) = 0 := by
    rw [integral_sub hprod_int hg_int]
    have hp : ∫ p : α × β, g₁ p.1 * g₂ p.2 / G ∂(μ.prod ν) = G := by
      rw [integral_prod _ hprod_int]
      dsimp only
      have hinner : ∀ x, ∫ y, g₁ x * g₂ y / G ∂ν = g₁ x * (G / G) := fun x => by
        simp_rw [mul_div_assoc]
        rw [integral_const_mul, integral_div, hG_eq₂]
      simp_rw [hinner, integral_mul_const, hG_eq₁]
      field_simp [hG_pos.ne']
    rw [hp]
    exact sub_self G
  -- Expand LHS integrals via Fubini
  have hI1 : ∫ p : α × β, g p * Real.log (g₁ p.1) ∂(μ.prod ν) = ∫ x, g₁ x * Real.log (g₁ x) ∂μ := by
    rw [integral_prod _ h1_int]
    congr 1; ext x
    dsimp only
    rw [integral_mul_const]
  have hI2 : ∫ p : α × β, g p * Real.log (g₂ p.2) ∂(μ.prod ν) = ∫ y, g₂ y * Real.log (g₂ y) ∂ν := by
    rw [integral_prod_symm _ h2_int]
    congr 1; ext y
    dsimp only
    rw [integral_mul_const]
  have hI3 : ∫ p : α × β, g p * Real.log G ∂(μ.prod ν) = G * Real.log G := by
    rw [integral_mul_const]
  have hlhs_eq :
      ∫ p, (g p * Real.log (g₁ p.1) + g p * Real.log (g₂ p.2) - g p * Real.log G - g p * Real.log (g p)) ∂(μ.prod ν) =
        (∫ x, g₁ x * Real.log (g₁ x) ∂μ) + (∫ y, g₂ y * Real.log (g₂ y) ∂ν) -
          G * Real.log G - ∫ p, g p * Real.log (g p) ∂(μ.prod ν) := by
    rw [integral_sub h123_int hglg_int, integral_sub h12_int h3_int, integral_add h1_int h2_int, hI1, hI2, hI3]
  -- Rewrite the conditional entropies using Fubini
  have hent1 : ∫ y, ent μ (fun x => g (x, y)) ∂ν =
      (∫ p, g p * Real.log (g p) ∂(μ.prod ν)) - ∫ y, g₂ y * Real.log (g₂ y) ∂ν := by
    unfold ent
    rw [integral_sub hglg_int.integral_prod_right (integrable_mul_log_of_bounds ν hg₂_meas hc hg₂_lo hg₂_hi)]
    rw [← integral_prod_symm (fun p => g p * Real.log (g p)) hglg_int]
  have hent2 : ∫ x, ent ν (fun y => g (x, y)) ∂μ =
      (∫ p, g p * Real.log (g p) ∂(μ.prod ν)) - ∫ x, g₁ x * Real.log (g₁ x) ∂μ := by
    unfold ent
    rw [integral_sub hglg_int.integral_prod_left (integrable_mul_log_of_bounds μ hg₁_meas hc hg₁_lo hg₁_hi)]
    rw [← integral_prod (fun p => g p * Real.log (g p)) hglg_int]
  rw [hent1, hent2]
  unfold ent
  linarith

/-! ### n-variable entropy tensorization on Measure.pi -/

private lemma ent_pi_le : ∀ (n : ℕ) (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (g : (Fin n → ℝ) → ℝ) (c C : ℝ),
    Measurable g → 0 < c → (∀ x, c ≤ g x) → (∀ x, g x ≤ C) →
    ent (Measure.pi ν) g ≤
      ∑ i : Fin n, ∫ x, ent (ν i) (fun t => g (Function.update x i t)) ∂(Measure.pi ν)
  | 0, ν, _, g, _, _, _, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      unfold ent
      have hconst : ∀ x : Fin 0 → ℝ, g x = g default := fun x => congrArg g (Subsingleton.elim x default)
      have h1 : ∫ x, g x ∂(Measure.pi ν) = g default := by
        simp_rw [hconst]; simp
      have h2 : ∫ x, g x * Real.log (g x) ∂(Measure.pi ν) = g default * Real.log (g default) := by
        simp_rw [hconst]; simp
      rw [h1, h2, sub_self]
  | n + 1, ν, hν, g, c, C, hg, hc, hlo, hhi => by
      let ν' : Fin n → Measure ℝ := fun j => ν j.succ
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp : MeasurePreserving e (Measure.pi ν) ((ν 0).prod (Measure.pi ν')) :=
        measurePreserving_piFinSuccAbove ν 0
      let g' : ℝ × (Fin n → ℝ) → ℝ := fun p => g (e.symm p)
      have hg' : Measurable g' := hg.comp e.symm.measurable
      have hlo' : ∀ p, c ≤ g' p := fun p => hlo (e.symm p)
      have hhi' : ∀ p, g' p ≤ C := fun p => hhi (e.symm p)
      -- Transfer ent (Measure.pi ν) g to ent ((ν 0).prod (Measure.pi ν')) g'
      have hent_eq : ent (Measure.pi ν) g = ent ((ν 0).prod (Measure.pi ν')) g' := by
        unfold ent
        have h1 : ∫ p, g' p ∂((ν 0).prod (Measure.pi ν')) = ∫ x, g x ∂(Measure.pi ν) := by
          rw [← hmp.integral_comp' (g := g')]
          congr 1; ext x; simp [g']
        have h2 : ∫ p, g' p * Real.log (g' p) ∂((ν 0).prod (Measure.pi ν')) =
            ∫ x, g x * Real.log (g x) ∂(Measure.pi ν) := by
          rw [← hmp.integral_comp' (g := fun p => g' p * Real.log (g' p))]
          congr 1; ext x; simp [g']
        rw [h1, h2]
      rw [hent_eq]
      -- Apply 2-variable tensorization
      have h2var := ent_prod_le (ν 0) (Measure.pi ν') hg' hc hlo' hhi'
      -- Apply induction hypothesis to the second term for each x₀
      have hIH : ∀ x₀ : ℝ,
          ent (Measure.pi ν') (fun y => g' (x₀, y)) ≤
            ∑ j : Fin n, ∫ y, ent (ν' j) (fun t => g' (x₀, Function.update y j t)) ∂(Measure.pi ν') :=
        fun x₀ => ent_pi_le n ν' (fun y => g' (x₀, y)) c C
          (hg'.comp (measurable_const.prodMk measurable_id)) hc
          (fun y => hlo' (x₀, y)) (fun y => hhi' (x₀, y))
      set L : ℝ := max |Real.log c| |Real.log C|
      -- Integrability of x₀ ↦ ent (Measure.pi ν') (fun y => g' (x₀, y))
      have hint_lhs : Integrable (fun x₀ => ent (Measure.pi ν') (fun y => g' (x₀, y))) (ν 0) := by
        have hm1 : Measurable (fun x₀ => ∫ y, g' (x₀, y) ∂(Measure.pi ν')) :=
          measurable_integral_prod_right (Measure.pi ν') hg'
        have hm2 : Measurable (fun x₀ => ∫ y, g' (x₀, y) * Real.log (g' (x₀, y)) ∂(Measure.pi ν')) :=
          measurable_integral_prod_right (Measure.pi ν') (hg'.mul (Real.measurable_log.comp hg'))
        exact integrable_of_measurable_bounded (ν 0) (hm2.sub (hm1.mul (Real.measurable_log.comp hm1)))
          (B := 2 * (C * L)) fun x₀ => abs_ent_le_of_bounds (Measure.pi ν')
            (hg'.comp (measurable_const.prodMk measurable_id)) hc
            (fun y => hlo' (x₀, y)) (fun y => hhi' (x₀, y))
      -- Integrability of each summand on (ν 0).prod (Measure.pi ν')
      have hterm_int : ∀ j : Fin n,
          Integrable (fun p : ℝ × (Fin n → ℝ) => ent (ν' j) (fun t => g' (p.1, Function.update p.2 j t)))
            ((ν 0).prod (Measure.pi ν')) := by
        intro j
        have hcomp : Measurable (fun q : (ℝ × (Fin n → ℝ)) × ℝ => g' (q.1.1, Function.update q.1.2 j q.2)) := by
          have hupd : Measurable (fun q : (ℝ × (Fin n → ℝ)) × ℝ => Function.update q.1.2 j q.2) := by
            refine measurable_pi_lambda _ fun k => ?_
            by_cases hk : k = j
            · subst hk; simp_rw [Function.update_self]; exact measurable_snd
            · simp_rw [Function.update_of_ne hk]
              exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
          exact hg'.comp ((measurable_fst.comp measurable_fst).prodMk hupd)
        have hm1 : Measurable (fun p : ℝ × (Fin n → ℝ) => ∫ t, g' (p.1, Function.update p.2 j t) ∂(ν' j)) :=
          measurable_integral_prod_right (ν' j) hcomp
        have hm2 : Measurable (fun p : ℝ × (Fin n → ℝ) =>
            ∫ t, g' (p.1, Function.update p.2 j t) * Real.log (g' (p.1, Function.update p.2 j t)) ∂(ν' j)) :=
          measurable_integral_prod_right (ν' j) (hcomp.mul (Real.measurable_log.comp hcomp))
        exact integrable_of_measurable_bounded ((ν 0).prod (Measure.pi ν'))
          (hm2.sub (hm1.mul (Real.measurable_log.comp hm1))) (B := 2 * (C * L)) fun p => by
            have hh : Measurable (fun t => g' (p.1, Function.update p.2 j t)) :=
              hcomp.comp (measurable_const.prodMk measurable_id)
            exact abs_ent_le_of_bounds (ν' j) hh hc
              (fun t => hlo' (p.1, Function.update p.2 j t))
              (fun t => hhi' (p.1, Function.update p.2 j t))
      have hint_rhs_j : ∀ j : Fin n,
          Integrable (fun x₀ => ∫ y, ent (ν' j) (fun t => g' (x₀, Function.update y j t)) ∂(Measure.pi ν')) (ν 0) :=
        fun j => (hterm_int j).integral_prod_left
      -- Integrate hIH over x₀
      have hIH_int :
          ∫ x₀, ent (Measure.pi ν') (fun y => g' (x₀, y)) ∂(ν 0) ≤
            ∑ j : Fin n, ∫ p : ℝ × (Fin n → ℝ),
              ent (ν' j) (fun t => g' (p.1, Function.update p.2 j t)) ∂((ν 0).prod (Measure.pi ν')) := by
        calc ∫ x₀, ent (Measure.pi ν') (fun y => g' (x₀, y)) ∂(ν 0)
            ≤ ∫ x₀, (∑ j : Fin n, ∫ y, ent (ν' j) (fun t => g' (x₀, Function.update y j t)) ∂(Measure.pi ν')) ∂(ν 0) :=
              integral_mono hint_lhs (integrable_finsetSum _ fun j _ => hint_rhs_j j) hIH
          _ = ∑ j : Fin n, ∫ x₀, ∫ y, ent (ν' j) (fun t => g' (x₀, Function.update y j t)) ∂(Measure.pi ν') ∂(ν 0) :=
              integral_finsetSum _ fun j _ => hint_rhs_j j
          _ = ∑ j : Fin n, ∫ p : ℝ × (Fin n → ℝ),
                ent (ν' j) (fun t => g' (p.1, Function.update p.2 j t)) ∂((ν 0).prod (Measure.pi ν')) := by
              congr 1; ext j
              exact (integral_prod _ (hterm_int j)).symm
      -- Identify the i = 0 term with the first term of h2var
      have hterm0 :
          ∫ y, ent (ν 0) (fun t => g' (t, y)) ∂(Measure.pi ν') =
            ∫ x, ent (ν 0) (fun t => g (Function.update x 0 t)) ∂(Measure.pi ν) := by
        have hprod0 : ∫ p : ℝ × (Fin n → ℝ), ent (ν 0) (fun t => g' (t, p.2)) ∂((ν 0).prod (Measure.pi ν')) =
            ∫ y, ent (ν 0) (fun t => g' (t, y)) ∂(Measure.pi ν') := by
          have hm1 : Measurable (fun y => ∫ t, g' (t, y) ∂(ν 0)) :=
            measurable_integral_prod_left (ν 0) hg'
          have hm2 : Measurable (fun y => ∫ t, g' (t, y) * Real.log (g' (t, y)) ∂(ν 0)) :=
            measurable_integral_prod_left (ν 0) (hg'.mul (Real.measurable_log.comp hg'))
          have hi : Integrable (fun p : ℝ × (Fin n → ℝ) => ent (ν 0) (fun t => g' (t, p.2)))
              ((ν 0).prod (Measure.pi ν')) :=
            integrable_of_measurable_bounded _ ((hm2.sub (hm1.mul (Real.measurable_log.comp hm1))).comp measurable_snd)
              (B := 2 * (C * L)) fun p => by
                have hh : Measurable (fun t => g' (t, p.2)) :=
                  hg'.comp (measurable_id.prodMk measurable_const)
                exact abs_ent_le_of_bounds (ν 0) hh hc
                  (fun t => hlo' (t, p.2)) (fun t => hhi' (t, p.2))
          rw [integral_prod_symm _ hi]
          simp
        rw [← hprod0, ← hmp.integral_comp' (g := fun p => ent (ν 0) (fun t => g' (t, p.2)))]
        congr 1; ext x
        congr 1; ext t
        show g (e.symm (t, (e x).2)) = g (Function.update x 0 t)
        congr 1; ext k
        refine Fin.cases ?_ ?_ k
        · simp [e]
        · intro j; simp [e, Fin.tail]
      -- Identify each i = j.succ term
      have hterm_succ : ∀ j : Fin n,
          ∫ p : ℝ × (Fin n → ℝ), ent (ν' j) (fun t => g' (p.1, Function.update p.2 j t)) ∂((ν 0).prod (Measure.pi ν')) =
            ∫ x, ent (ν j.succ) (fun t => g (Function.update x j.succ t)) ∂(Measure.pi ν) := by
        intro j
        rw [← hmp.integral_comp' (g := fun p => ent (ν' j) (fun t => g' (p.1, Function.update p.2 j t)))]
        congr 1; ext x
        congr 1; ext t
        show g (e.symm ((e x).1, Function.update (e x).2 j t)) = g (Function.update x j.succ t)
        congr 1; ext k
        refine Fin.cases ?_ ?_ k
        · simp [e, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro m
          by_cases hm : m = j
          · subst hm; simp [e]
          · simp [e, hm, Fin.tail]
      rw [Fin.sum_univ_succ, ← hterm0]
      simp_rw [← hterm_succ]
      linarith

/-! ### 1-variable Modified Logarithmic Sobolev Inequality -/

private lemma ent_exp_le {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    {h : α → ℝ} {B : ℝ} (hh : Measurable h) (hB : ∀ t, |h t| ≤ B) (h₀ lam : ℝ) :
    ent ρ (fun t => Real.exp (lam * h t)) ≤
      ∫ t, Real.exp (lam * h t) * phi (-lam * (h t - h₀)) ∂ρ := by
  set g : α → ℝ := fun t => Real.exp (lam * h t)
  set c : ℝ := Real.exp (lam * h₀)
  set G : ℝ := ∫ t, g t ∂ρ
  have hg_meas : Measurable g := Real.measurable_exp.comp (measurable_const.mul hh)
  have hlo : ∀ t, Real.exp (-|lam| * B) ≤ g t := fun t => by
    apply Real.exp_le_exp.mpr
    have h1 : -(lam * h t) ≤ |lam| * B := by
      calc -(lam * h t) ≤ |lam * h t| := neg_le_abs _
        _ = |lam| * |h t| := abs_mul lam (h t)
        _ ≤ |lam| * B := mul_le_mul_of_nonneg_left (hB t) (abs_nonneg _)
    linarith
  have hhi : ∀ t, g t ≤ Real.exp (|lam| * B) := fun t => by
    apply Real.exp_le_exp.mpr
    calc lam * h t ≤ |lam * h t| := le_abs_self _
      _ = |lam| * |h t| := abs_mul lam (h t)
      _ ≤ |lam| * B := mul_le_mul_of_nonneg_left (hB t) (abs_nonneg _)
  have hg_int : Integrable g ρ := integrable_of_bounds ρ hg_meas (Real.exp_pos _) hlo hhi
  have hG_pos : 0 < G := lt_of_lt_of_le (Real.exp_pos _) (integral_ge_of_bound ρ hg_int hlo)
  have hc_pos : 0 < c := Real.exp_pos _
  have hlog_ineq : G * Real.log c - G * Real.log G ≤ c - G := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hc_pos hG_pos)
    rw [Real.log_div hc_pos.ne' hG_pos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hG_pos.le
    have h3 : G * (c / G - 1) = c - G := by field_simp [hG_pos.ne']
    linarith
  have hglg_int : Integrable (fun t => g t * (lam * h t)) ρ :=
    integrable_of_measurable_bounded ρ (hg_meas.mul (measurable_const.mul hh))
      (B := Real.exp (|lam| * B) * (|lam| * B)) fun t => by
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_mul]
        exact mul_le_mul (hhi t) (mul_le_mul_of_nonneg_left (hB t) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
  have hrew : ∀ t, g t * phi (-lam * (h t - h₀)) =
      g t * (lam * h t) - g t * (lam * h₀) - g t + c := by
    intro t
    unfold phi
    have hexp : g t * Real.exp (-lam * (h t - h₀)) = c := by
      simp only [g, c, ← Real.exp_add]
      congr 1; ring
    linarith
  have hc_int : ∫ _ : α, c ∂ρ = c := by simp
  have hint1 : Integrable (fun t => g t * (lam * h t) - g t * (lam * h₀)) ρ :=
    hglg_int.sub (hg_int.mul_const (lam * h₀))
  have hint2 : Integrable (fun t => g t * (lam * h t) - g t * (lam * h₀) - g t) ρ :=
    hint1.sub hg_int
  change ent ρ g ≤ ∫ t, g t * phi (-lam * (h t - h₀)) ∂ρ
  simp_rw [hrew]
  rw [integral_add hint2 (integrable_const c), integral_sub hint1 hg_int,
    integral_sub hglg_int (hg_int.mul_const (lam * h₀)), integral_mul_const, hc_int]
  unfold ent
  simp_rw [show ∀ t, g t * Real.log (g t) = g t * (lam * h t) from fun t => by simp [g]]
  have hlogc : Real.log c = lam * h₀ := Real.log_exp (lam * h₀)
  rw [hlogc] at hlog_ineq
  linarith

/-! ### Clamped max-subset-sum and self-bounding property -/

private def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clamp_mem_Icc (t : ℝ) : clamp t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp_eq_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp t = t := by
  unfold clamp
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma clamp_zero : clamp 0 = 0 := by
  norm_num [clamp]

private lemma measurable_clamp : Measurable clamp :=
  measurable_const.max (measurable_const.min measurable_id)

private noncomputable def fClamped {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (x : Fin n → ℝ) : ℝ :=
  OMA.S_mo_419856.maxSubsetSum F hF (fun i => clamp (x i))

private lemma measurable_fClamped {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty) :
    Measurable (fClamped F hF) := by
  have h1 : Measurable (F.sup' hF fun S => fun x : Fin n → ℝ => ∑ j ∈ S, clamp (x j)) :=
    Finset.measurable_sup' hF fun S _ =>
      Finset.measurable_sum S fun j _ => measurable_clamp.comp (measurable_pi_apply j)
  convert h1 using 1
  ext x
  simp [fClamped, OMA.S_mo_419856.maxSubsetSum, Finset.sup'_apply]

private lemma fClamped_nonneg {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (x : Fin n → ℝ) : 0 ≤ fClamped F hF x := by
  have ⟨S, hS⟩ := hF
  calc (0 : ℝ) ≤ ∑ j ∈ S, clamp (x j) := Finset.sum_nonneg fun j _ => (clamp_mem_Icc (x j)).1
    _ ≤ fClamped F hF x := Finset.le_sup' (fun S => ∑ j ∈ S, clamp (x j)) hS

private lemma fClamped_le_n {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (x : Fin n → ℝ) : fClamped F hF x ≤ n := by
  unfold fClamped OMA.S_mo_419856.maxSubsetSum
  refine Finset.sup'_le hF _ fun S _ => ?_
  calc ∑ j ∈ S, clamp (x j) ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ => (clamp_mem_Icc (x j)).2
    _ = (S.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast (le_trans (Finset.card_le_univ S) (by simp))

private lemma mul_fClamped_bounds {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (t : ℝ) (x : Fin n → ℝ) :
    -|t| * n ≤ t * fClamped F hF x ∧ t * fClamped F hF x ≤ |t| * n := by
  have hnn := fClamped_nonneg F hF x
  have hle := fClamped_le_n F hF x
  exact ⟨by nlinarith [neg_abs_le t, abs_nonneg t], by nlinarith [le_abs_self t, abs_nonneg t]⟩

private lemma fClamped_sub_update_nonneg {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ fClamped F hF x - fClamped F hF (Function.update x i 0) := by
  rw [sub_nonneg]
  unfold fClamped OMA.S_mo_419856.maxSubsetSum
  refine Finset.sup'_le hF _ fun S hS => ?_
  calc ∑ j ∈ S, clamp (Function.update x i 0 j)
      ≤ ∑ j ∈ S, clamp (x j) := Finset.sum_le_sum fun j _ => by
        by_cases hj : j = i
        · subst hj; simp [clamp_zero, (clamp_mem_Icc _).1]
        · simp [Function.update_of_ne hj]
    _ ≤ F.sup' hF (fun S => ∑ j ∈ S, clamp (x j)) :=
        Finset.le_sup' (fun S => ∑ j ∈ S, clamp (x j)) hS

private lemma fClamped_sub_update_le_clamp {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (x : Fin n → ℝ) (i : Fin n) :
    fClamped F hF x - fClamped F hF (Function.update x i 0) ≤ clamp (x i) := by
  rw [sub_le_iff_le_add]
  unfold fClamped OMA.S_mo_419856.maxSubsetSum
  refine Finset.sup'_le hF _ fun S hS => ?_
  have hsum : ∑ j ∈ S, clamp (x j) ≤ clamp (x i) + ∑ j ∈ S, clamp (Function.update x i 0 j) := by
    by_cases hi : i ∈ S
    · have h1 : ∑ j ∈ S, clamp (x j) = clamp (x i) + ∑ j ∈ S.erase i, clamp (x j) :=
        (Finset.add_sum_erase S (fun j => clamp (x j)) hi).symm
      have h2 : ∑ j ∈ S, clamp (Function.update x i 0 j) =
          clamp 0 + ∑ j ∈ S.erase i, clamp (Function.update x i 0 j) := by
        rw [← Finset.add_sum_erase S (fun j => clamp (Function.update x i 0 j)) hi, Function.update_self]
      have h3 : ∑ j ∈ S.erase i, clamp (Function.update x i 0 j) = ∑ j ∈ S.erase i, clamp (x j) :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [h1, h2, h3, clamp_zero, zero_add]
    · have h3 : ∑ j ∈ S, clamp (Function.update x i 0 j) = ∑ j ∈ S, clamp (x j) :=
        Finset.sum_congr rfl fun j hj => by
          have hne : j ≠ i := fun h => hi (by rwa [← h])
          rw [Function.update_of_ne hne]
      rw [h3]
      linarith [(clamp_mem_Icc (x i)).1]
  have hsup : ∑ j ∈ S, clamp (Function.update x i 0 j) ≤
      F.sup' hF (fun S => ∑ j ∈ S, clamp (Function.update x i 0 j)) :=
    Finset.le_sup' (fun S => ∑ j ∈ S, clamp (Function.update x i 0 j)) hS
  linarith

private lemma fClamped_self_bounding {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (x : Fin n → ℝ) :
    ∑ i : Fin n, (fClamped F hF x - fClamped F hF (Function.update x i 0)) ≤ fClamped F hF x := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup' hF (fun S => ∑ j ∈ S, clamp (x j))
  have hterm : ∀ i : Fin n,
      fClamped F hF x - fClamped F hF (Function.update x i 0) ≤ if i ∈ S then clamp (x i) else 0 := by
    intro i
    split_ifs with hi
    · exact fClamped_sub_update_le_clamp F hF x i
    · have hge : fClamped F hF x ≤ fClamped F hF (Function.update x i 0) := by
        unfold fClamped OMA.S_mo_419856.maxSubsetSum
        rw [hmax]
        have heq : ∑ j ∈ S, clamp (x j) = ∑ j ∈ S, clamp (Function.update x i 0 j) :=
          Finset.sum_congr rfl fun j hj => by
            have hne : j ≠ i := fun h => hi (by rwa [← h])
            rw [Function.update_of_ne hne]
        rw [heq]
        exact Finset.le_sup' (fun T => ∑ j ∈ T, clamp (Function.update x i 0 j)) hS
      linarith
  calc ∑ i : Fin n, (fClamped F hF x - fClamped F hF (Function.update x i 0))
      ≤ ∑ i : Fin n, (if i ∈ S then clamp (x i) else 0) := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ i ∈ S, clamp (x i) := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = fClamped F hF x := hmax.symm

/-! ### Entropy inequality for self-bounding functions on Measure.pi -/

private lemma integral_update_collapse {n : ℕ} (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (i : Fin n) {G : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hG : Measurable G) (hB : ∀ x, |G x| ≤ B) :
    ∫ x, (∫ s, G (Function.update x i s) ∂(ν i)) ∂(Measure.pi ν) = ∫ x, G x ∂(Measure.pi ν) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let ei : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmpi : MeasurePreserving ei (Measure.pi ν)
        ((ν i).prod (Measure.pi fun j : Fin m => ν (i.succAbove j))) :=
      measurePreserving_piFinSuccAbove ν i
    have hcomp_eq : ∀ x s, G (Function.update x i s) = G (ei.symm (s, (ei x).2)) := by
      intro x s
      congr 1; ext k
      by_cases hk : k = i
      · subst hk; simp [ei]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [ei, Fin.removeNth]
    have hG'_meas : Measurable (fun p : ℝ × (Fin m → ℝ) => G (ei.symm p)) :=
      hG.comp ei.symm.measurable
    have hG'_int : Integrable (fun p : ℝ × (Fin m → ℝ) => G (ei.symm p))
        ((ν i).prod (Measure.pi fun j : Fin m => ν (i.succAbove j))) :=
      integrable_of_measurable_bounded _ hG'_meas fun p => hB (ei.symm p)
    have h1 : ∫ x, (∫ s, G (Function.update x i s) ∂(ν i)) ∂(Measure.pi ν) =
        ∫ p : ℝ × (Fin m → ℝ), (∫ s, G (ei.symm (s, p.2)) ∂(ν i))
          ∂((ν i).prod (Measure.pi fun j : Fin m => ν (i.succAbove j))) := by
      rw [← hmpi.integral_comp' (g := fun p => ∫ s, G (ei.symm (s, p.2)) ∂(ν i))]
      congr 1; ext x; congr 1; ext s; exact hcomp_eq x s
    rw [h1]
    have hint_outer : Integrable (fun p : ℝ × (Fin m → ℝ) => ∫ s, G (ei.symm (s, p.2)) ∂(ν i))
        ((ν i).prod (Measure.pi fun j : Fin m => ν (i.succAbove j))) :=
      integrable_of_measurable_bounded _
        ((measurable_integral_prod_left (ν i) hG'_meas).comp measurable_snd)
        (B := B) fun p => by
          calc |∫ s, G (ei.symm (s, p.2)) ∂(ν i)|
              ≤ ∫ s, |G (ei.symm (s, p.2))| ∂(ν i) := abs_integral_le_integral_abs
            _ ≤ B := integral_le_of_bound (ν i)
                (integrable_of_measurable_bounded (ν i)
                  (hG'_meas.comp (measurable_id.prodMk measurable_const))
                  (fun s => hB _)).abs (fun s => hB _)
    rw [integral_prod_symm _ hint_outer]
    simp only [integral_const, probReal_univ, one_smul]
    rw [← integral_prod_symm (fun p => G (ei.symm p)) hG'_int]
    rw [← hmpi.integral_comp' (g := fun p => G (ei.symm p))]
    congr 1; ext x; simp

private lemma measurable_update_coord {n : ℕ} (i : Fin n) :
    Measurable (fun q : (Fin n → ℝ) × ℝ => Function.update q.1 i q.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  by_cases hk : k = i
  · subst hk; simp_rw [Function.update_self]; exact measurable_snd
  · simp_rw [Function.update_of_ne hk]; exact (measurable_pi_apply k).comp measurable_fst

private lemma measurable_update_const {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Measurable (fun s : ℝ => Function.update x i s) :=
  (measurable_update_coord i).comp ((measurable_const (a := x)).prodMk measurable_id)

private lemma coord_ent_exp_pt {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (i : Fin n) (t : ℝ) (x : Fin n → ℝ) :
    ent ρ (fun s => Real.exp (t * fClamped F hF (Function.update x i s))) ≤
      ∫ s, Real.exp (t * fClamped F hF (Function.update x i s)) *
        (fClamped F hF (Function.update x i s) - fClamped F hF (Function.update x i 0)) * phi (-t) ∂ρ := by
  set f := fClamped F hF
  have hf_meas : Measurable f := measurable_fClamped F hF
  have hupd : Measurable (fun s => f (Function.update x i s)) :=
    hf_meas.comp (measurable_update_const x i)
  have h1 := ent_exp_le ρ hupd (B := n)
    (fun s => by rw [abs_of_nonneg (fClamped_nonneg F hF _)]; exact fClamped_le_n F hF _)
    (f (Function.update x i 0)) t
  have hhi : ∀ s, Real.exp (t * f (Function.update x i s)) ≤ Real.exp (|t| * n) := fun s =>
    Real.exp_le_exp.mpr (mul_fClamped_bounds F hF t _).2
  have hsub_nn : ∀ s, 0 ≤ f (Function.update x i s) - f (Function.update x i 0) := fun s => by
    have := fClamped_sub_update_nonneg F hF (Function.update x i s) i
    rwa [Function.update_idem] at this
  have hsub_le1 : ∀ s, f (Function.update x i s) - f (Function.update x i 0) ≤ 1 := fun s => by
    have hle := fClamped_sub_update_le_clamp F hF (Function.update x i s) i
    rw [Function.update_idem, Function.update_self] at hle
    exact le_trans hle (clamp_mem_Icc s).2
  have hL_meas : Measurable (fun s => Real.exp (t * f (Function.update x i s)) *
      phi (-t * (f (Function.update x i s) - f (Function.update x i 0)))) :=
    (Real.measurable_exp.comp (measurable_const.mul hupd)).mul
      (((Real.measurable_exp.comp (measurable_const.mul (hupd.sub measurable_const))).sub
        (measurable_const.mul (hupd.sub measurable_const))).sub measurable_const)
  have hintL : Integrable (fun s => Real.exp (t * f (Function.update x i s)) *
      phi (-t * (f (Function.update x i s) - f (Function.update x i 0)))) ρ :=
    integrable_of_measurable_bounded ρ hL_meas
      (B := Real.exp (|t| * n) * phi (-t)) fun s => by
        rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (phi_nonneg _))]
        have hpm := phi_mul_le t (f (Function.update x i s) - f (Function.update x i 0))
          (hsub_nn s) (hsub_le1 s)
        have hpm2 := le_trans hpm (mul_le_of_le_one_left (phi_nonneg _) (hsub_le1 s))
        exact mul_le_mul (hhi s) hpm2 (phi_nonneg _) (Real.exp_pos _).le
  have hR_meas : Measurable (fun s => Real.exp (t * f (Function.update x i s)) *
      (f (Function.update x i s) - f (Function.update x i 0)) * phi (-t)) :=
    ((Real.measurable_exp.comp (measurable_const.mul hupd)).mul (hupd.sub measurable_const)).mul
      measurable_const
  have hintR : Integrable (fun s => Real.exp (t * f (Function.update x i s)) *
      (f (Function.update x i s) - f (Function.update x i 0)) * phi (-t)) ρ :=
    integrable_of_measurable_bounded ρ hR_meas
      (B := Real.exp (|t| * n) * phi (-t)) fun s => by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hsub_nn s)) (phi_nonneg _))]
        calc Real.exp (t * f (Function.update x i s)) *
              (f (Function.update x i s) - f (Function.update x i 0)) * phi (-t)
            ≤ Real.exp (|t| * n) * 1 * phi (-t) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hhi s) (hsub_le1 s) (hsub_nn s) (Real.exp_pos _).le)
                (phi_nonneg _)
          _ = Real.exp (|t| * n) * phi (-t) := by rw [mul_one]
  refine le_trans h1 (integral_mono hintL hintR fun s => ?_)
  have hpm := phi_mul_le t (f (Function.update x i s) - f (Function.update x i 0))
    (hsub_nn s) (hsub_le1 s)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpm (Real.exp_pos _).le

private lemma coord_ent_exp_le {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (i : Fin n) (t : ℝ) :
    ∫ x, ent (ν i) (fun s => Real.exp (t * fClamped F hF (Function.update x i s))) ∂(Measure.pi ν) ≤
      ∫ x, Real.exp (t * fClamped F hF x) *
        (fClamped F hF x - fClamped F hF (Function.update x i 0)) * phi (-t) ∂(Measure.pi ν) := by
  set P := Measure.pi ν
  set f := fClamped F hF
  set G_i : (Fin n → ℝ) → ℝ := fun x => Real.exp (t * f x) * (f x - f (Function.update x i 0)) * phi (-t)
  have hf_meas : Measurable f := measurable_fClamped F hF
  have hlo : ∀ x, Real.exp (-|t| * n) ≤ Real.exp (t * f x) := fun x =>
    Real.exp_le_exp.mpr (mul_fClamped_bounds F hF t x).1
  have hhi : ∀ x, Real.exp (t * f x) ≤ Real.exp (|t| * n) := fun x =>
    Real.exp_le_exp.mpr (mul_fClamped_bounds F hF t x).2
  have hupd0_meas : Measurable (fun x : Fin n → ℝ => Function.update x i 0) :=
    (measurable_update_coord i).comp (measurable_id.prodMk measurable_const)
  have hG_i_meas : Measurable G_i :=
    ((Real.measurable_exp.comp (measurable_const.mul hf_meas)).mul
      (hf_meas.sub (hf_meas.comp hupd0_meas))).mul measurable_const
  have hG_i_bound : ∀ x, |G_i x| ≤ Real.exp (|t| * n) * phi (-t) := fun x => by
    have hnn := fClamped_sub_update_nonneg F hF x i
    have hle1 := le_trans (fClamped_sub_update_le_clamp F hF x i) (clamp_mem_Icc (x i)).2
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hnn) (phi_nonneg _))]
    calc Real.exp (t * f x) * (f x - f (Function.update x i 0)) * phi (-t)
        ≤ Real.exp (|t| * n) * 1 * phi (-t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hhi x) hle1 hnn (Real.exp_pos _).le) (phi_nonneg _)
      _ = Real.exp (|t| * n) * phi (-t) := by rw [mul_one]
  have hcomp_s : Measurable (fun q : (Fin n → ℝ) × ℝ => Real.exp (t * f (Function.update q.1 i q.2))) :=
    Real.measurable_exp.comp (measurable_const.mul (hf_meas.comp (measurable_update_coord i)))
  have hint_ent_i : Integrable (fun x => ent (ν i) (fun s => Real.exp (t * f (Function.update x i s)))) P :=
    integrable_ent_prod_right P (ν i) hcomp_s (Real.exp_pos (-|t| * n))
      (fun q => hlo (Function.update q.1 i q.2)) (fun q => hhi (Function.update q.1 i q.2))
  have hcomp_G : Measurable (fun q : (Fin n → ℝ) × ℝ => G_i (Function.update q.1 i q.2)) :=
    hG_i_meas.comp (measurable_update_coord i)
  have hint_rhs_i : Integrable (fun x => ∫ s, G_i (Function.update x i s) ∂(ν i)) P :=
    integrable_integral_prod_right_bounded P (ν i) hcomp_G (fun q => hG_i_bound (Function.update q.1 i q.2))
  calc ∫ x, ent (ν i) (fun s => Real.exp (t * f (Function.update x i s))) ∂P
      ≤ ∫ x, (∫ s, G_i (Function.update x i s) ∂(ν i)) ∂P := by
        refine integral_mono hint_ent_i hint_rhs_i fun x => ?_
        have hpt := coord_ent_exp_pt F hF (ν i) i t x
        simpa only [G_i, Function.update_idem] using hpt
    _ = ∫ x, G_i x ∂P := integral_update_collapse ν i hG_i_meas hG_i_bound

private lemma ent_exp_fClamped_le {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (t : ℝ) :
    ent (Measure.pi ν) (fun x => Real.exp (t * fClamped F hF x)) ≤
      phi (-t) * ∫ x, fClamped F hF x * Real.exp (t * fClamped F hF x) ∂(Measure.pi ν) := by
  set P := Measure.pi ν
  set f := fClamped F hF
  have hf_meas : Measurable f := measurable_fClamped F hF
  have hf_nn : ∀ x, 0 ≤ f x := fClamped_nonneg F hF
  have hf_le : ∀ x, f x ≤ n := fClamped_le_n F hF
  have hlo : ∀ x, Real.exp (-|t| * n) ≤ Real.exp (t * f x) := fun x =>
    Real.exp_le_exp.mpr (mul_fClamped_bounds F hF t x).1
  have hhi : ∀ x, Real.exp (t * f x) ≤ Real.exp (|t| * n) := fun x =>
    Real.exp_le_exp.mpr (mul_fClamped_bounds F hF t x).2
  have hent_pi := ent_pi_le n ν (fun x => Real.exp (t * f x)) (Real.exp (-|t| * n)) (Real.exp (|t| * n))
    (Real.measurable_exp.comp (measurable_const.mul hf_meas)) (Real.exp_pos _) hlo hhi
  have hint_term : ∀ i : Fin n,
      Integrable (fun x => Real.exp (t * f x) * (f x - f (Function.update x i 0)) * phi (-t)) P := by
    intro i
    have hupd0_meas : Measurable (fun x : Fin n → ℝ => Function.update x i 0) :=
      (measurable_update_coord i).comp (measurable_id.prodMk measurable_const)
    exact integrable_of_measurable_bounded P
      (((Real.measurable_exp.comp (measurable_const.mul hf_meas)).mul
        (hf_meas.sub (hf_meas.comp hupd0_meas))).mul measurable_const)
      (B := Real.exp (|t| * n) * phi (-t)) fun x => by
        have hnn := fClamped_sub_update_nonneg F hF x i
        have hle1 := le_trans (fClamped_sub_update_le_clamp F hF x i) (clamp_mem_Icc (x i)).2
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hnn) (phi_nonneg _))]
        calc Real.exp (t * f x) * (f x - f (Function.update x i 0)) * phi (-t)
            ≤ Real.exp (|t| * n) * 1 * phi (-t) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hhi x) hle1 hnn (Real.exp_pos _).le) (phi_nonneg _)
          _ = Real.exp (|t| * n) * phi (-t) := by rw [mul_one]
  have hint_M' : Integrable (fun x => f x * Real.exp (t * f x)) P :=
    integrable_of_measurable_bounded P
      (hf_meas.mul (Real.measurable_exp.comp (measurable_const.mul hf_meas)))
      (B := n * Real.exp (|t| * n)) fun x => by
        rw [abs_of_nonneg (mul_nonneg (hf_nn x) (Real.exp_pos _).le)]
        exact mul_le_mul (hf_le x) (hhi x) (Real.exp_pos _).le (Nat.cast_nonneg n)
  calc ent P (fun x => Real.exp (t * f x))
      ≤ ∑ i : Fin n, ∫ x, Real.exp (t * f x) * (f x - f (Function.update x i 0)) * phi (-t) ∂P :=
        le_trans hent_pi (Finset.sum_le_sum fun i _ => coord_ent_exp_le F hF ν i t)
    _ = ∫ x, (∑ i : Fin n, Real.exp (t * f x) * (f x - f (Function.update x i 0)) * phi (-t)) ∂P :=
        (integral_finsetSum _ fun i _ => hint_term i).symm
    _ ≤ ∫ x, (phi (-t) * (f x * Real.exp (t * f x))) ∂P := by
        refine integral_mono (integrable_finsetSum _ fun i _ => hint_term i)
          (hint_M'.const_mul (phi (-t))) fun x => ?_
        have hfact : ∑ i : Fin n, Real.exp (t * f x) * (f x - f (Function.update x i 0)) * phi (-t) =
            phi (-t) * (Real.exp (t * f x) * ∑ i : Fin n, (f x - f (Function.update x i 0))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          congr 1; ext i; ring
        rw [hfact, show phi (-t) * (f x * Real.exp (t * f x)) =
          phi (-t) * (Real.exp (t * f x) * f x) by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (fClamped_self_bounding F hF x) (Real.exp_pos _).le)
          (phi_nonneg _)
    _ = phi (-t) * ∫ x, f x * Real.exp (t * f x) ∂P := integral_const_mul _ _

/-! ### Herbst argument and unified MGF bound -/

private lemma mgf_hasDerivAt {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P] (lam : ℝ) :
    HasDerivAt (fun t => ∫ x, Real.exp (t * fClamped F hF x) ∂P)
      (∫ x, fClamped F hF x * Real.exp (lam * fClamped F hF x) ∂P) lam := by
  set f := fClamped F hF
  have hf_meas : Measurable f := measurable_fClamped F hF
  have hf_nn : ∀ x, 0 ≤ f x := fClamped_nonneg F hF
  have hf_le : ∀ x, f x ≤ n := fClamped_le_n F hF
  have hF_meas : ∀ᶠ t in 𝓝 lam, AEStronglyMeasurable (fun x => Real.exp (t * f x)) P :=
    Eventually.of_forall fun t => (Real.measurable_exp.comp (measurable_const.mul hf_meas)).aestronglyMeasurable
  have hF_int : Integrable (fun x => Real.exp (lam * f x)) P :=
    integrable_of_bounds P (Real.measurable_exp.comp (measurable_const.mul hf_meas))
      (Real.exp_pos (-|lam| * n))
      (fun x => Real.exp_le_exp.mpr (mul_fClamped_bounds F hF lam x).1)
      (fun x => Real.exp_le_exp.mpr (mul_fClamped_bounds F hF lam x).2)
  have hF'_meas : AEStronglyMeasurable (fun x => f x * Real.exp (lam * f x)) P :=
    (hf_meas.mul (Real.measurable_exp.comp (measurable_const.mul hf_meas))).aestronglyMeasurable
  set B : ℝ := (n : ℝ) * Real.exp ((|lam| + 1) * n)
  have hbound : ∀ᵐ x ∂P, ∀ t ∈ Metric.ball lam 1, ‖f x * Real.exp (t * f x)‖ ≤ B := by
    refine ae_of_all _ fun x t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht_le : t ≤ |lam| + 1 := by linarith [le_abs_self lam, (abs_sub_le_iff.mp ht.le).1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn x) (Real.exp_pos _).le)]
    refine mul_le_mul (hf_le x) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Nat.cast_nonneg n)
    have h1 : t * f x ≤ (|lam| + 1) * f x := mul_le_mul_of_nonneg_right ht_le (hf_nn x)
    have h2 : (|lam| + 1) * f x ≤ (|lam| + 1) * n :=
      mul_le_mul_of_nonneg_left (hf_le x) (by positivity)
    linarith
  have hderiv : ∀ᵐ x ∂P, ∀ t ∈ Metric.ball lam 1,
      HasDerivAt (fun s => Real.exp (s * f x)) (f x * Real.exp (t * f x)) t := by
    refine ae_of_all _ fun x t _ => ?_
    have h1 : HasDerivAt (fun s => s * f x) (1 * f x) t := (hasDerivAt_id t).mul_const (f x)
    have h2 := h1.exp
    simpa [one_mul, mul_comm] using h2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds lam zero_lt_one)
    hF_meas hF_int hF'_meas hbound (integrable_const B) hderiv).2

private lemma log_mgf_le {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (lam : ℝ) :
    Real.log (∫ x, Real.exp (lam * fClamped F hF x) ∂(Measure.pi ν)) ≤
      (Real.exp lam - 1) * ∫ x, fClamped F hF x ∂(Measure.pi ν) := by
  set P := Measure.pi ν
  set f := fClamped F hF
  set E : ℝ := ∫ x, f x ∂P
  set M : ℝ → ℝ := fun t => ∫ x, Real.exp (t * f x) ∂P
  set M' : ℝ → ℝ := fun t => ∫ x, f x * Real.exp (t * f x) ∂P
  set Ψ : ℝ → ℝ := fun t => Real.log (M t)
  have hf_meas : Measurable f := measurable_fClamped F hF
  have hM_pos : ∀ t, 0 < M t := fun t => by
    have hlo : ∀ x, Real.exp (-|t| * n) ≤ Real.exp (t * f x) := fun x =>
      Real.exp_le_exp.mpr (mul_fClamped_bounds F hF t x).1
    have hhi : ∀ x, Real.exp (t * f x) ≤ Real.exp (|t| * n) := fun x =>
      Real.exp_le_exp.mpr (mul_fClamped_bounds F hF t x).2
    have hint := integrable_of_bounds P (Real.measurable_exp.comp (measurable_const.mul hf_meas))
      (Real.exp_pos _) hlo hhi
    exact lt_of_lt_of_le (Real.exp_pos _) (integral_ge_of_bound P hint hlo)
  have hΨ_deriv : ∀ t, HasDerivAt Ψ (M' t / M t) t := fun t =>
    (mgf_hasDerivAt F hF P t).log (hM_pos t).ne'
  -- Differential inequality: (1 - exp (-t)) * Ψ'(t) ≤ Ψ(t) for all t ∈ ℝ
  have hdiff_ineq : ∀ t : ℝ, (1 - Real.exp (-t)) * (M' t / M t) - Ψ t ≤ 0 := by
    intro t
    have hent_le := ent_exp_fClamped_le F hF ν t
    have hent_eq : ent P (fun x => Real.exp (t * f x)) = t * M' t - M t * Ψ t := by
      unfold ent M M' Ψ
      congr 1
      have hrew : ∀ x, Real.exp (t * f x) * Real.log (Real.exp (t * f x)) =
          t * (f x * Real.exp (t * f x)) := fun x => by
        rw [Real.log_exp]; ring
      simp_rw [hrew]
      exact integral_const_mul t _
    rw [hent_eq] at hent_le
    have hdiv := div_le_div_of_nonneg_right hent_le (hM_pos t).le
    have hM_ne : M t ≠ 0 := (hM_pos t).ne'
    have h1 : (t * M' t - M t * Ψ t) / M t = t * (M' t / M t) - Ψ t := by
      field_simp [hM_ne]
    have h2 : phi (-t) * M' t / M t = (Real.exp (-t) + t - 1) * (M' t / M t) := by
      unfold phi; field_simp [hM_ne]; ring
    rw [h1, h2] at hdiv
    linarith
  -- Define H(t) = Ψ(t) / (exp t - 1) and show H'(t) ≤ 0 for t ≠ 0
  set H : ℝ → ℝ := fun t => Ψ t / (Real.exp t - 1)
  have hH_deriv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt H ((M' t / M t * (Real.exp t - 1) - Ψ t * Real.exp t) / (Real.exp t - 1) ^ 2) t := by
    intro t ht
    have hden : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using Real.exp_injective.ne ht)
    have h1 : HasDerivAt (fun s => Real.exp s - 1) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).sub_const 1
    exact (hΨ_deriv t).div h1 hden
  have hH_deriv_nonpos : ∀ t : ℝ, t ≠ 0 → deriv H t ≤ 0 := by
    intro t ht
    rw [(hH_deriv t ht).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hkey : M' t / M t * (Real.exp t - 1) - Ψ t * Real.exp t =
        Real.exp t * ((1 - Real.exp (-t)) * (M' t / M t) - Ψ t) := by
      have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (M' t / M t) * hexp
    rw [hkey]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le (hdiff_ineq t)
  -- Show H(t) → E as t → 0 in 𝓝[≠] 0
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, M]
  have hΨ'_0 : HasDerivAt Ψ E 0 := by
    have h := hΨ_deriv 0
    have hM0 : M 0 = 1 := by simp [M]
    have hM'0 : M' 0 = E := by simp [M', E]
    simpa [hM0, hM'0] using h
  have hH_tendsto : Tendsto H (𝓝[≠] 0) (𝓝 E) := by
    have h1 : Tendsto (fun t => t⁻¹ * (Ψ t - Ψ 0)) (𝓝[≠] 0) (𝓝 E) := by
      simpa [slope_def_field] using hasDerivAt_iff_tendsto_slope_zero.mp hΨ'_0
    have h2 : Tendsto (fun t => t⁻¹ * (Real.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope_def_field] using hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
    have hdiv := h1.div h2 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    change (t⁻¹ * (Ψ t - Ψ 0)) / (t⁻¹ * (Real.exp t - 1)) = Ψ t / (Real.exp t - 1)
    rw [hΨ0, sub_zero]
    field_simp [ht0]
  -- Conclude for all lam ∈ ℝ
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hanti : AntitoneOn H (Set.Iio 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iio 0) ?_ ?_ ?_
      · exact fun t ht => (hH_deriv t (ne_of_lt ht)).differentiableAt.continuousAt.continuousWithinAt
      · intro t ht
        have ht' : t ∈ Set.Iio (0 : ℝ) := interior_subset ht
        exact (hH_deriv t (ne_of_lt ht')).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Iio (0 : ℝ) := interior_subset ht
        exact hH_deriv_nonpos t (ne_of_lt ht')
    have hE_le : E ≤ H lam := by
      have htend : Tendsto H (𝓝[<] 0) (𝓝 E) :=
        hH_tendsto.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_lt ht)
      have hev : ∀ᶠ t in 𝓝[<] 0, H t ≤ H lam := by
        filter_upwards [Ioo_mem_nhdsLT hneg] with t ht
        exact hanti hneg ht.2 ht.1.le
      exact le_of_tendsto htend hev
    have hden_neg : Real.exp lam - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg)
    have hmul := mul_le_mul_of_nonpos_right hE_le hden_neg.le
    have hcancel : H lam * (Real.exp lam - 1) = Ψ lam := div_mul_cancel₀ (Ψ lam) hden_neg.ne
    linarith
  · simp
  · have hanti : AntitoneOn H (Set.Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
      · exact fun t ht => (hH_deriv t (ne_of_gt ht)).differentiableAt.continuousAt.continuousWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ioi (0 : ℝ) := interior_subset ht
        exact (hH_deriv t (ne_of_gt ht')).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ioi (0 : ℝ) := interior_subset ht
        exact hH_deriv_nonpos t (ne_of_gt ht')
    have hle_E : H lam ≤ E := by
      have htend : Tendsto H (𝓝[>] 0) (𝓝 E) :=
        hH_tendsto.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
      have hev : ∀ᶠ t in 𝓝[>] 0, H lam ≤ H t := by
        filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
        exact hanti ht.1 hpos ht.2.le
      exact ge_of_tendsto htend hev
    have hden_pos : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
    have hmul := mul_le_mul_of_nonneg_right hle_E hden_pos.le
    have hcancel : H lam * (Real.exp lam - 1) = Ψ lam := div_mul_cancel₀ (Ψ lam) hden_pos.ne'
    linarith

/-! ### Chernoff tail bounds on product space -/

private lemma tail_bound_pi {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let P := Measure.pi ν
    let f := fClamped F hF
    let E := ∫ x, f x ∂P
    (P {x | |f x - E| > E / 2}).toReal ≤ 2 * Real.exp (-E / 10) := by
  intro P f E
  have hf_meas : Measurable f := measurable_fClamped F hF
  have hf_nn : ∀ x, 0 ≤ f x := fClamped_nonneg F hF
  have hE_nn : 0 ≤ E := integral_nonneg hf_nn
  have hexp_int : ∀ lam : ℝ, Integrable (fun x => Real.exp (lam * f x)) P := fun lam =>
    integrable_of_bounds P (Real.measurable_exp.comp (measurable_const.mul hf_meas))
      (Real.exp_pos (-|lam| * n))
      (fun x => Real.exp_le_exp.mpr (mul_fClamped_bounds F hF lam x).1)
      (fun x => Real.exp_le_exp.mpr (mul_fClamped_bounds F hF lam x).2)
  have hmgf : ∀ lam : ℝ, ∫ x, Real.exp (lam * f x) ∂P ≤ Real.exp ((Real.exp lam - 1) * E) := by
    intro lam
    have hpos : 0 < ∫ x, Real.exp (lam * f x) ∂P :=
      lt_of_lt_of_le (Real.exp_pos _)
        (integral_ge_of_bound P (hexp_int lam) fun x =>
          Real.exp_le_exp.mpr (mul_fClamped_bounds F hF lam x).1)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (log_mgf_le F hF ν lam)
  -- Upper tail: f x > (3/2) * E with lam = 2 / 5
  have hupper : (P {x | f x - E > E / 2}).toReal ≤ Real.exp (-E / 10) := by
    set lam : ℝ := 2 / 5
    have hsub : {x | f x - E > E / 2} ⊆ {x | Real.exp (lam * (3 / 2 * E)) ≤ Real.exp (lam * f x)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun x => (Real.exp_pos (lam * f x)).le)
      (hexp_int lam) (Real.exp (lam * (3 / 2 * E)))
    have hle1 : (P {x | f x - E > E / 2}).toReal ≤
        (P {x | Real.exp (lam * (3 / 2 * E)) ≤ Real.exp (lam * f x)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    have hle2 : (P {x | Real.exp (lam * (3 / 2 * E)) ≤ Real.exp (lam * f x)}).toReal ≤
        Real.exp (-(lam * (3 / 2 * E))) * ∫ x, Real.exp (lam * f x) ∂P := by
      have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-(lam * (3 / 2 * E)))).le
      have hcancel : Real.exp (-(lam * (3 / 2 * E))) * Real.exp (lam * (3 / 2 * E)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact hmul
    calc (P {x | f x - E > E / 2}).toReal
        ≤ Real.exp (-(lam * (3 / 2 * E))) * ∫ x, Real.exp (lam * f x) ∂P := le_trans hle1 hle2
      _ ≤ Real.exp (-(lam * (3 / 2 * E))) * Real.exp ((Real.exp lam - 1) * E) :=
          mul_le_mul_of_nonneg_left (hmgf lam) (Real.exp_pos _).le
      _ = Real.exp ((Real.exp lam - 1 - 3 / 2 * lam) * E) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-E / 10) := by
          apply Real.exp_le_exp.mpr
          have hb := exp_two_fifths_bound
          nlinarith
  -- Lower tail: E - f x > E / 2 with lam = -1 / 2
  have hlower : (P {x | E - f x > E / 2}).toReal ≤ Real.exp (-E / 10) := by
    set lam : ℝ := -1 / 2
    have hsub : {x | E - f x > E / 2} ⊆ {x | Real.exp (lam * (1 / 2 * E)) ≤ Real.exp (lam * f x)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun x => (Real.exp_pos (lam * f x)).le)
      (hexp_int lam) (Real.exp (lam * (1 / 2 * E)))
    have hle1 : (P {x | E - f x > E / 2}).toReal ≤
        (P {x | Real.exp (lam * (1 / 2 * E)) ≤ Real.exp (lam * f x)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
    have hle2 : (P {x | Real.exp (lam * (1 / 2 * E)) ≤ Real.exp (lam * f x)}).toReal ≤
        Real.exp (-(lam * (1 / 2 * E))) * ∫ x, Real.exp (lam * f x) ∂P := by
      have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-(lam * (1 / 2 * E)))).le
      have hcancel : Real.exp (-(lam * (1 / 2 * E))) * Real.exp (lam * (1 / 2 * E)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact hmul
    calc (P {x | E - f x > E / 2}).toReal
        ≤ Real.exp (-(lam * (1 / 2 * E))) * ∫ x, Real.exp (lam * f x) ∂P := le_trans hle1 hle2
      _ ≤ Real.exp (-(lam * (1 / 2 * E))) * Real.exp ((Real.exp lam - 1) * E) :=
          mul_le_mul_of_nonneg_left (hmgf lam) (Real.exp_pos _).le
      _ = Real.exp ((Real.exp lam - 1 - 1 / 2 * lam) * E) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-E / 10) := by
          apply Real.exp_le_exp.mpr
          have hb := exp_neg_half_bound
          nlinarith
  -- Union bound
  have hunion : {x | |f x - E| > E / 2} ⊆ {x | f x - E > E / 2} ∪ {x | E - f x > E / 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases lt_or_ge (f x - E) 0 with hlt | hge
    · right; rw [abs_of_neg hlt] at hx; linarith
    · left; rw [abs_of_nonneg hge] at hx; linarith
  have hmeas_union : (P {x | |f x - E| > E / 2}).toReal ≤
      (P {x | f x - E > E / 2}).toReal + (P {x | E - f x > E / 2}).toReal := by
    have h1 := measure_mono hunion (μ := P)
    have h2 := measure_union_le (μ := P) {x | f x - E > E / 2} {x | E - f x > E / 2}
    have h3 : P {x | |f x - E| > E / 2} ≤ P {x | f x - E > E / 2} + P {x | E - f x > E / 2} :=
      le_trans h1 h2
    have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) h3
    rwa [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h4
  linarith

private lemma solution_aux : type_of% @OMA.S_mo_419856.main := by
  refine ⟨2, by norm_num, 10, by norm_num, ?_⟩
  intro n F hF Ω _ μ _ X hX_meas hX_indep hX_range c₁ hc₁
  let φ : Ω → (Fin n → ℝ) := fun ω i => X i ω
  have hφ_meas : Measurable φ := measurable_pi_lambda _ hX_meas
  let ν : Fin n → Measure ℝ := fun i => μ.map (X i)
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    Measure.isProbabilityMeasure_map (hX_meas i).aemeasurable
  have hmap : μ.map φ = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX_meas i).aemeasurable)).mp hX_indep
  have hpt : ∀ ω, OMA.S_mo_419856.maxSubsetSum F hF (φ ω) = fClamped F hF (φ ω) := fun ω => by
    unfold fClamped
    congr 1; ext i
    exact (clamp_eq_self (hX_range i ω)).symm
  have hE_eq : ∫ ω, OMA.S_mo_419856.maxSubsetSum F hF (φ ω) ∂μ =
      ∫ x, fClamped F hF x ∂(Measure.pi ν) := by
    simp_rw [hpt]
    rw [← hmap, integral_map hφ_meas.aemeasurable (measurable_fClamped F hF).aestronglyMeasurable]
  set E := ∫ x, fClamped F hF x ∂(Measure.pi ν)
  have hS_meas : MeasurableSet {x : Fin n → ℝ | |fClamped F hF x - E| > E / 2} :=
    measurableSet_lt measurable_const (((measurable_fClamped F hF).sub measurable_const).abs)
  have hprob_eq :
      μ {ω | |OMA.S_mo_419856.maxSubsetSum F hF (φ ω) -
          ∫ ω', OMA.S_mo_419856.maxSubsetSum F hF (φ ω') ∂μ| >
        (∫ ω', OMA.S_mo_419856.maxSubsetSum F hF (φ ω') ∂μ) / 2} =
      Measure.pi ν {x | |fClamped F hF x - E| > E / 2} := by
    rw [← hmap, Measure.map_apply hφ_meas hS_meas]
    congr 1; ext ω
    change |OMA.S_mo_419856.maxSubsetSum F hF (φ ω) -
        ∫ ω', OMA.S_mo_419856.maxSubsetSum F hF (φ ω') ∂μ| >
      (∫ ω', OMA.S_mo_419856.maxSubsetSum F hF (φ ω') ∂μ) / 2 ↔
      |fClamped F hF (φ ω) - E| > E / 2
    rw [hE_eq, hpt]
  rw [hprob_eq]
  have htail := tail_bound_pi F hF ν
  have hc₁' : c₁ ≤ E := hE_eq ▸ hc₁
  have hexp_mono : Real.exp (-E / 10) ≤ Real.exp (-c₁ / 10) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

end OMA.P_mo_419856

theorem OMA.solution : type_of% @OMA.S_mo_419856.main :=
  OMA.P_mo_419856.solution_aux
