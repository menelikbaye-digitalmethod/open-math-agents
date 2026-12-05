import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1
import Mathlib

/-!
# Dyadic Ratio Upper Bound via Laurent Leading-Term Asymptotic and Weak BSD Rank Lower Bound

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R1.H2` (frequent upper bound
`2 ^ (finrank ℤ E.Point) * (‖L (1 + 2⁻¹ ^ (n + 1))‖ / ‖L (1 + 2⁻¹ ^ n)‖) ≤ 3`) to two
canonical hypotheses:

- `H1` (Laurent leading-term asymptotic at `s = 1`): for every elliptic curve `E/K` and
  meromorphic continuation `L`, there exist `d : ℤ` and `c : ℂ` with `c ≠ 0` such that
  `meromorphicOrderAt L 1 = d` and `(2 : ℂ) ^ (n * d) * L (1 + 2⁻¹ ^ n) → c` as `n → ∞`.
- `H2` (Weak BSD lower bound on analytic order over number fields): for every elliptic
  curve `E/K`, meromorphic continuation `L`, and `d : ℤ` with `meromorphicOrderAt L 1 = d`,
  we have `Module.finrank ℤ E.Point ≤ d`.

In `main`, writing `g n = (2 : ℂ) ^ (n * d) * L (z n)`, we deduce `‖g n‖ → ‖c‖ > 0`,
hence `‖g (n + 1)‖ / ‖g n‖ → 1` and
`2 ^ r * (‖L (z (n + 1))‖ / ‖L (z n)‖) ≤ 2 ^ d * (‖L (z (n + 1))‖ / ‖L (z n)‖) = ‖g (n + 1)‖ / ‖g n‖`
since `r ≤ d`. Because `1 < 3`, the upper bound holds eventually and hence frequently.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1

open Filter Topology WeierstrassCurve

/-- Laurent leading-term asymptotic along the dyadic sequence `z n = 1 + 2⁻¹ ^ n`:
`L` has finite meromorphic order `d : ℤ` at `1` and non-zero leading coefficient `c ≠ 0`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    ∃ (d : ℤ) (c : ℂ), meromorphicOrderAt L 1 = (d : WithTop ℤ) ∧ c ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ (2 : ℂ) ^ ((n : ℤ) * d) * L (1 + (2 : ℂ)⁻¹ ^ n)) atTop (𝓝 c)

/-- Weak BSD lower bound on analytic order over number fields: the algebraic Mordell-Weil
rank `Module.finrank ℤ E.Point` is at most the analytic order `d` of `L` at `s = 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ) (d : ℤ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (d : WithTop ℤ) →
    (Module.finrank ℤ E.Point : ℤ) ≤ d

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨d, c, hord, hc, htend⟩ := h1 K E L hL
  have hle : (Module.finrank ℤ E.Point : ℤ) ≤ d := h2 K E L d hL hord
  let z : ℕ → ℂ := fun n ↦ 1 + (2 : ℂ)⁻¹ ^ n
  let g : ℕ → ℂ := fun n ↦ (2 : ℂ) ^ ((n : ℤ) * d) * L (z n)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hnorm : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 ‖c‖) := htend.norm
  have hnorm_succ : Tendsto (fun n ↦ ‖g (n + 1)‖) atTop (𝓝 ‖c‖) :=
    hnorm.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n ↦ ‖g (n + 1)‖ / ‖g n‖) atTop (𝓝 1) := by
    have hdiv := hnorm_succ.div hnorm (ne_of_gt hc_pos)
    simpa [Pi.div_def, div_self (ne_of_gt hc_pos)] using hdiv
  have hev_ratio : ∀ᶠ n in atTop, ‖g (n + 1)‖ / ‖g n‖ ≤ (3 : ℝ) := by
    have hlt : (1 : ℝ) < 3 := by norm_num
    exact (hratio.eventually (Iio_mem_nhds hlt)).mono fun _ hx ↦ le_of_lt hx
  have hev : ∀ᶠ n in atTop,
      (2 : ℝ) ^ Module.finrank ℤ E.Point * (‖L (z (n + 1))‖ / ‖L (z n)‖) ≤ 3 := by
    refine hev_ratio.mono fun n hn ↦ ?_
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hnorm_pow : ∀ m : ℕ, ‖(2 : ℂ) ^ ((m : ℤ) * d)‖ = (2 : ℝ) ^ ((m : ℤ) * d) := by
      intro m
      rw [norm_zpow, Complex.norm_ofNat]
    have hgn : ‖g n‖ = (2 : ℝ) ^ ((n : ℤ) * d) * ‖L (z n)‖ := by
      simp only [g, norm_mul, hnorm_pow]
    have hgn1 : ‖g (n + 1)‖ = (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) * d) * ‖L (z (n + 1))‖ := by
      simp only [g, norm_mul, hnorm_pow]
    have hpow_split : (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) * d) =
        (2 : ℝ) ^ d * (2 : ℝ) ^ ((n : ℤ) * d) := by
      rw [← zpow_add₀ (ne_of_gt h2pos)]
      congr 1
      push_cast
      ring
    have hratio_eq : ‖g (n + 1)‖ / ‖g n‖ = (2 : ℝ) ^ d * (‖L (z (n + 1))‖ / ‖L (z n)‖) := by
      rw [hgn1, hgn, hpow_split]
      have hpos : (2 : ℝ) ^ ((n : ℤ) * d) ≠ 0 := ne_of_gt (zpow_pos h2pos _)
      field_simp [hpos]
    have hpow_le : (2 : ℝ) ^ (Module.finrank ℤ E.Point : ℤ) ≤ (2 : ℝ) ^ d :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    have hpow_le' : (2 : ℝ) ^ Module.finrank ℤ E.Point ≤ (2 : ℝ) ^ d := by
      simpa [zpow_natCast] using hpow_le
    have hnonneg : 0 ≤ ‖L (z (n + 1))‖ / ‖L (z n)‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    calc (2 : ℝ) ^ Module.finrank ℤ E.Point * (‖L (z (n + 1))‖ / ‖L (z n)‖)
        ≤ (2 : ℝ) ^ d * (‖L (z (n + 1))‖ / ‖L (z n)‖) :=
          mul_le_mul_of_nonneg_right hpow_le' hnonneg
      _ = ‖g (n + 1)‖ / ‖g n‖ := hratio_eq.symm
      _ ≤ 3 := hn
  exact hev.frequently

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1_H2_R1
