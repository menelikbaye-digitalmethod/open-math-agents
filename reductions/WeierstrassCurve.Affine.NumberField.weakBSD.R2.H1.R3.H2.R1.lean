import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R1 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2
-- Credit: @meat-daemon-404

/-!
# Finite logarithmic-moment test from entire continuation and abscissa bound

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2` (existence of an entire-growth
majorant `M` and finite-cutoff polynomial multipliers `q` bounding the truncated logarithmic
moments of `E.LFunction` at `s = 2`) to two canonical hypotheses:

1. `H1` (Hasse-Weil entire analytic continuation over number fields): every elliptic curve `E`
   over a number field `K` admits an entire continuation `L` of `E.LSeries`.
2. `H2` (Abscissa of absolute convergence): `LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ 3 / 2`.

In `main` we take the constant polynomial multiplier `q = 1` and majorant
`M k = ‖iteratedDeriv k L 2 / k!‖ + (k!)⁻¹`. Entireness of `L` yields `Summable (fun k ↦ M k * R^k)`
for all `R ≥ 0`, and `tendsto_truncated_logarithmic_moment` from the parent reduction provides a
sufficiently large cutoff `X ≥ N` where all truncated moments `u X k` (`k ≤ N`) lie within
`(k!)⁻¹` of the Taylor coefficients `iteratedDeriv k L 2 / k!`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1

open Filter Topology Set
open scoped BigOperators

/-- Hasse-Weil entire analytic continuation over every number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Absolute convergence of `E.LSeries` on `Re s > 3/2` over every number field `K`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (E.LFunction n : ℂ)) ≤ ((3 / 2 : ℝ) : EReal)

lemma summable_taylor_coeff_mul_pow {L : ℂ → ℂ} (hL : Differentiable ℂ L) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv k L 2 / (k.factorial : ℂ)‖ * R ^ k) := by
  have hR1 : (0 : ℝ) < R + 1 := by linarith
  have hz : ((2 : ℂ) + ((R + 1 : ℝ) : ℂ)) ∈ Metric.ball (2 : ℂ) (R + 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR1]
    linarith
  have hsum := Complex.hasSum_taylorSeries_on_ball (f := L) (c := (2 : ℂ)) (r := R + 2)
    hL.differentiableOn hz
  have htend : Tendsto (fun k : ℕ ↦ ‖iteratedDeriv k L 2 / (k.factorial : ℂ)‖ * (R + 1) ^ k)
      atTop (𝓝 0) := by
    have h0 := hsum.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at h0
    refine h0.congr fun k ↦ ?_
    simp only [add_sub_cancel_left, smul_eq_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR1, div_eq_inv_mul, mul_assoc]
    ring
  obtain ⟨C, hC⟩ := htend.isBoundedUnder_le
  have hC_ev : ∀ᶠ k in atTop, ‖iteratedDeriv k L 2 / (k.factorial : ℂ)‖ * (R + 1) ^ k ≤ C := hC
  obtain ⟨K, hK⟩ := eventually_atTop.mp hC_ev
  have hratio_lt : R / (R + 1) < 1 := (div_lt_one hR1).mpr (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ max C 0 * (R / (R + 1)) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hR (le_of_lt hR1)) hratio_lt).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_ge_atTop K] with k hk
  rw [Real.norm_of_nonneg (by positivity)]
  have hbk : ‖iteratedDeriv k L 2 / (k.factorial : ℂ)‖ * (R + 1) ^ k ≤ max C 0 :=
    le_trans (hK k hk) (le_max_left C 0)
  have hpos_pow : (0 : ℝ) < (R + 1) ^ k := pow_pos hR1 k
  have hle : ‖iteratedDeriv k L 2 / (k.factorial : ℂ)‖ ≤ max C 0 / (R + 1) ^ k :=
    (le_div_iff₀ hpos_pow).mpr hbk
  calc ‖iteratedDeriv k L 2 / (k.factorial : ℂ)‖ * R ^ k
      ≤ (max C 0 / (R + 1) ^ k) * R ^ k := mul_le_mul_of_nonneg_right hle (pow_nonneg hR k)
    _ = max C 0 * (R / (R + 1)) ^ k := by rw [div_pow]; ring

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3.H2 := by
  intro han habsc K _ _ _ E _
  obtain ⟨L, hL⟩ := han K E
  have hab := habsc K E
  let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  let u := fun (X k : ℕ) ↦ (-1 : ℂ) ^ k *
    (∑ m ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] f) 2 m) / (k.factorial : ℂ)
  let a : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] f) 2 / (k.factorial : ℂ)
  have hdiff : Differentiable ℂ L := fun z ↦ (hL.1 z).differentiableAt
  have h2 : LSeries.abscissaOfAbsConv f < (2 : ℂ).re := by
    apply hab.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    norm_num
  have hagree : L =ᶠ[𝓝 (2 : ℂ)] LSeries f := by
    filter_upwards [(Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)] with s hs
    exact hL.2 s hs
  have ha_eq : ∀ k : ℕ, a k = iteratedDeriv k L 2 / (k.factorial : ℂ) := by
    intro k
    have hd : iteratedDeriv k L 2 = iteratedDeriv k (LSeries f) 2 := hagree.iteratedDeriv_eq k
    rw [hd, LSeries_iteratedDeriv k h2]
  let M : ℕ → ℝ := fun k ↦ ‖a k‖ + (k.factorial : ℝ)⁻¹
  refine ⟨M, fun k ↦ by positivity, fun R hR ↦ ?_, fun N ↦ ?_⟩
  · have h1 : Summable (fun k : ℕ ↦ ‖a k‖ * R ^ k) := by
      simpa [ha_eq] using summable_taylor_coeff_mul_pow hdiff R hR
    have h2' : Summable (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * R ^ k) := by
      simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial R
    simpa [M, add_mul] using h1.add h2'
  · have hev : ∀ k ∈ Finset.range (N + 1),
        ∀ᶠ X in atTop, ‖u X k - a k‖ ≤ (k.factorial : ℝ)⁻¹ := by
      intro k _
      have ht : Tendsto (fun X ↦ u X k) atTop (𝓝 (a k)) :=
        OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3.tendsto_truncated_logarithmic_moment hab k
      have hpos : (0 : ℝ) < (k.factorial : ℝ)⁻¹ := by positivity
      have hsub : Tendsto (fun X ↦ ‖u X k - a k‖) atTop (𝓝 0) := by
        simpa [sub_self] using (ht.sub_const (a k)).norm
      filter_upwards [hsub.eventually (gt_mem_nhds hpos)] with X hX
      exact le_of_lt hX
    have hall : ∀ᶠ X in atTop, N ≤ X ∧ ∀ k ∈ Finset.range (N + 1),
        ‖u X k - a k‖ ≤ (k.factorial : ℝ)⁻¹ :=
      (eventually_ge_atTop N).and ((Finset.eventually_all (Finset.range (N + 1))).mpr hev)
    obtain ⟨X, hXN, hXbound⟩ := hall.exists
    refine ⟨X, hXN, (1 : Polynomial ℂ), by simp, fun k hk ↦ ?_⟩
    constructor
    · by_cases hk0 : k = 0
      · subst hk0
        simp [M]
      · simp [Polynomial.coeff_one, hk0, M]
        positivity
    · have hsum_eq : (∑ j ∈ Finset.range (k + 1), (1 : Polynomial ℂ).coeff j * u X (k - j)) =
          u X k := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj0
          simp [Polynomial.coeff_one, hj0]
        · intro h0
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
      rw [hsum_eq]
      have htri : ‖u X k‖ ≤ ‖a k‖ + ‖u X k - a k‖ := by
        calc ‖u X k‖ = ‖a k + (u X k - a k)‖ := by ring_nf
          _ ≤ ‖a k‖ + ‖u X k - a k‖ := norm_add_le _ _
      have hkb := hXbound k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      dsimp only [M]; linarith

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R1
