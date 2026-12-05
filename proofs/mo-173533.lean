import OMAStatements.S_mo_173533
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
Proof of `OMA.S_mo_173533.main` (MathOverflow 173533 — Is the universal constant in Caccioppoli's
inequality one?).

We prove that the universal constant `C = 1/2 < 1` works for every smooth harmonic function `u`
on any open disk `B_R ⊂ ℝ²` and every `0 < R' < R` (with `u²` integrable on `B_R \ B_{R'}`):
  `∫_{B_{R'}} |∇u|² ≤ (1 / (2 (R - R')²)) ∫_{B_R \ B_{R'}} u²`.
In particular, `C = 1` holds and is strictly non-optimal.

Proof via 2D Almgren frequency monotonicity in polar coordinates:
For any `R' < R₁ < R`, define `U(r, θ) = u(r cos θ, r sin θ)`,
  `F(r) = ∫_{-π}^π U(r, θ)² dθ`,   `E(r) = ∫_{B_r} |∇u|² = ∫_0^r s ∫_{-π}^π |∇u(s cos θ, s sin θ)|² dθ ds`.
Using only Fubini (`intervalIntegral_swap_of_continuousOn`) and 1D FTC on polar rectangles:
1. **2D Rellich identity**: `∫_{-π}^π (r U_r)² dθ = ∫_{-π}^π U_θ² dθ`, whence
   `E'(r) = 2 r ∫_{-π}^π U_r² dθ`.
2. **2D Green identity**: `E(r) = ∫_{-π}^π r U U_r dθ` and `F'(r) = 2 E(r) / r`.
3. **Almgren frequency monotonicity**: By 1D Cauchy–Schwarz on `[-π, π]`,
   `N(r) = E(r) / F(r)` satisfies `N'(r) ≥ 0` on `[R', R₁]`.
4. **Gronwall growth + elementary power bound**: Integrating `F'/F = 2 N(r)/r ≥ 2 N(R')/r` gives
   `F(r) ≥ F(R') (r / R')^{2 ν}` (`ν = N(R')`), hence
   `∫_{B_{R₁} \ B_{R'}} u² ≥ F(R') (R')² ((1 + x)^m - 1) / m` with `m = 2ν + 2 > 2`, `x = (R₁ - R')/R'`.
   The elementary inequality `(1 + x)^m - 1 ≥ m (m - 2) x²` (for all real `m > 2`, `x > 0`)
   immediately yields `E(R') ≤ (1 / (2 (R₁ - R')²)) ∫_{B_{R₁} \ B_{R'}} u²`.
   Bounding `∫_{B_{R₁} \ B_{R'}} u² ≤ ∫_{B_R \ B_{R'}} u²` and letting `R₁ → R⁻` finishes the proof.
-/

namespace OMA.P_mo_173533

open OMA.S_mo_173533 MeasureTheory Filter
open scoped ContDiff Topology

-- ============================================================================
-- Section 1: Smoothness, partial derivatives, and Schwarz symmetry on `ball2 R`
-- ============================================================================

private lemma isOpen_ball2 (R : ℝ) : IsOpen (ball2 R) :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private lemma polar_mem_ball2 {R r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) (θ : ℝ) :
    (r * Real.cos θ, r * Real.sin θ) ∈ ball2 R := by
  show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < R ^ 2
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ; nlinarith
  rw [hsq]
  exact sq_lt_sq' (by linarith) hr

private lemma dx_eq_fderiv {M : Set (ℝ × ℝ)} (hM : IsOpen M) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f M) {p : ℝ × ℝ} (hp : p ∈ M) :
    dx f p = fderiv ℝ f p (1, 0) := by
  have hdiff : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by decide)).differentiableAt (hM.mem_nhds hp)
  have hline : HasDerivAt (fun t : ℝ => (t, p.2)) (1, (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv

private lemma dy_eq_fderiv {M : Set (ℝ × ℝ)} (hM : IsOpen M) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f M) {p : ℝ × ℝ} (hp : p ∈ M) :
    dy f p = fderiv ℝ f p (0, 1) := by
  have hdiff : DifferentiableAt ℝ f p :=
    (hf.differentiableOn (by decide)).differentiableAt (hM.mem_nhds hp)
  have hline : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv

private lemma contDiffOn_dx {M : Set (ℝ × ℝ)} (hM : IsOpen M) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f M) : ContDiffOn ℝ ∞ (dx f) M := by
  have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) M := hf.fderiv_of_isOpen hM (by rfl : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hev : ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p (1, 0)) M :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hf'
  exact hev.congr (fun p hp => dx_eq_fderiv hM hf hp)

private lemma contDiffOn_dy {M : Set (ℝ × ℝ)} (hM : IsOpen M) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f M) : ContDiffOn ℝ ∞ (dy f) M := by
  have hf' : ContDiffOn ℝ ∞ (fderiv ℝ f) M := hf.fderiv_of_isOpen hM (by rfl : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hev : ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p (0, 1)) M :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hf'
  exact hev.congr (fun p hp => dy_eq_fderiv hM hf hp)

private lemma dx_dy_eq_dy_dx {M : Set (ℝ × ℝ)} (hM : IsOpen M) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f M) {p : ℝ × ℝ} (hp : p ∈ M) :
    dx (dy f) p = dy (dx f) p := by
  have hfat : ContDiffAt ℝ ∞ f p := hf.contDiffAt (hM.mem_nhds hp)
  have hsymm : fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) :=
    hfat.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide) (1, 0) (0, 1)
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hfat.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hLHS : dx (dy f) p = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    rw [dx_eq_fderiv hM (contDiffOn_dy hM hf) hp]
    have hev : dy f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (0, 1) := by
      filter_upwards [hM.mem_nhds hp] with q hq
      exact dy_eq_fderiv hM hf hq
    rw [hev.fderiv_eq]
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
      hf_diff.hasFDerivAt).fderiv
    exact congr_arg (fun L => L (1, 0)) hcomp
  have hRHS : dy (dx f) p = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    rw [dy_eq_fderiv hM (contDiffOn_dx hM hf) hp]
    have hev : dx f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (1, 0) := by
      filter_upwards [hM.mem_nhds hp] with q hq
      exact dx_eq_fderiv hM hf hq
    rw [hev.fderiv_eq]
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
      hf_diff.hasFDerivAt).fderiv
    exact congr_arg (fun L => L (0, 1)) hcomp
  rw [hLHS, hRHS, hsymm]

-- Polar chain rules for any smooth function on `ball2 R`.
private lemma hasDerivAt_polar_r {R : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (ball2 R))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => f (s * Real.cos θ, s * Real.sin θ))
      (Real.cos θ * dx f (r * Real.cos θ, r * Real.sin θ) +
       Real.sin θ * dy f (r * Real.cos θ, r * Real.sin θ)) r := by
  have hm : (r * Real.cos θ, r * Real.sin θ) ∈ ball2 R := polar_mem_ball2 hr0 hr θ
  have hf_at : DifferentiableAt ℝ f (r * Real.cos θ, r * Real.sin θ) :=
    (hf.differentiableOn (by decide)).differentiableAt ((isOpen_ball2 R).mem_nhds hm)
  have hγ : HasDerivAt (fun s : ℝ => (s * Real.cos θ, s * Real.sin θ)) (Real.cos θ, Real.sin θ) r := by
    simpa using ((hasDerivAt_id r).mul_const (Real.cos θ)).prodMk ((hasDerivAt_id r).mul_const (Real.sin θ))
  have hcomp := hf_at.hasFDerivAt.comp_hasDerivAt r hγ
  have hdecomp : (Real.cos θ, Real.sin θ) = Real.cos θ • (1, (0 : ℝ)) + Real.sin θ • ((0 : ℝ), 1) := by
    ext <;> simp
  have hval : fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ) =
      Real.cos θ * dx f (r * Real.cos θ, r * Real.sin θ) +
      Real.sin θ * dy f (r * Real.cos θ, r * Real.sin θ) := by
    have h := congr_arg (fderiv ℝ f (r * Real.cos θ, r * Real.sin θ)) hdecomp
    rw [map_add, map_smul, map_smul, ← dx_eq_fderiv (isOpen_ball2 R) hf hm,
      ← dy_eq_fderiv (isOpen_ball2 R) hf hm] at h
    simpa [smul_eq_mul] using h
  rwa [hval] at hcomp

private lemma hasDerivAt_polar_θ {R : ℝ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (ball2 R))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < R) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => f (r * Real.cos φ, r * Real.sin φ))
      ((-r * Real.sin θ) * dx f (r * Real.cos θ, r * Real.sin θ) +
       (r * Real.cos θ) * dy f (r * Real.cos θ, r * Real.sin θ)) θ := by
  have hm : (r * Real.cos θ, r * Real.sin θ) ∈ ball2 R := polar_mem_ball2 hr0 hr θ
  have hf_at : DifferentiableAt ℝ f (r * Real.cos θ, r * Real.sin θ) :=
    (hf.differentiableOn (by decide)).differentiableAt ((isOpen_ball2 R).mem_nhds hm)
  have hγ : HasDerivAt (fun φ : ℝ => (r * Real.cos φ, r * Real.sin φ))
      (-r * Real.sin θ, r * Real.cos θ) θ := by
    have h1 : HasDerivAt (fun φ : ℝ => r * Real.cos φ) (-r * Real.sin θ) θ := by
      have h := (Real.hasDerivAt_cos θ).const_mul r
      have hv : r * -Real.sin θ = -r * Real.sin θ := by ring
      rwa [hv] at h
    exact h1.prodMk ((Real.hasDerivAt_sin θ).const_mul r)
  have hcomp := hf_at.hasFDerivAt.comp_hasDerivAt θ hγ
  have hdecomp : (-r * Real.sin θ, r * Real.cos θ) =
      (-r * Real.sin θ) • (1, (0 : ℝ)) + (r * Real.cos θ) • ((0 : ℝ), 1) := by
    ext <;> simp
  have hval : fderiv ℝ f (r * Real.cos θ, r * Real.sin θ) (-r * Real.sin θ, r * Real.cos θ) =
      (-r * Real.sin θ) * dx f (r * Real.cos θ, r * Real.sin θ) +
      (r * Real.cos θ) * dy f (r * Real.cos θ, r * Real.sin θ) := by
    have h := congr_arg (fderiv ℝ f (r * Real.cos θ, r * Real.sin θ)) hdecomp
    rw [map_add, map_smul, map_smul, ← dx_eq_fderiv (isOpen_ball2 R) hf hm,
      ← dy_eq_fderiv (isOpen_ball2 R) hf hm] at h
    simpa [smul_eq_mul] using h
  rwa [hval] at hcomp

-- ============================================================================
-- Section 2: Opaque Fubini + polar integral conversions on disks and annuli
-- ============================================================================

private lemma intervalIntegral_swap_of_continuousOn {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.uIcc a b ×ˢ Set.uIcc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hsub : Set.Ioc a b ×ˢ Set.Ioc c d ⊆ Set.uIcc a b ×ˢ Set.uIcc c d :=
      Set.prod_mono
        (Set.Ioc_subset_Icc_self.trans (by rw [Set.uIcc_of_le hab]))
        (Set.Ioc_subset_Icc_self.trans (by rw [Set.uIcc_of_le hcd]))
    exact (hf.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set hsub
  exact MeasureTheory.integral_integral_swap hint

private lemma continuousOn_slice_snd {f : ℝ → ℝ → ℝ} {s t : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (s ×ˢ t)) {r : ℝ} (hr : r ∈ s) :
    ContinuousOn (fun θ => f r θ) t :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ => ⟨hr, hθ⟩)

private lemma continuousOn_slice_fst {f : ℝ → ℝ → ℝ} {s t : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (s ×ˢ t)) {θ : ℝ} (hθ : θ ∈ t) :
    ContinuousOn (fun r => f r θ) s :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr, hθ⟩)

private lemma continuousOn_intervalIntegral_of_continuousOn {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (_hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun r => ∫ θ in c..d, f r θ) (Set.Icc a b) := by
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.Icc a b ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.continuousOn_iff]
  intro r0 hr0 ε hε
  have hlen_pos : 0 < d - c + 1 := by linarith
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / (d - c + 1)) (div_pos hε hlen_pos) with ⟨δ, hδ, hdist⟩
  refine ⟨δ, hδ, fun r hr hrr0 => ?_⟩
  have hc_r : ContinuousOn (fun θ => f r θ) (Set.uIcc c d) := by
    rw [Set.uIcc_of_le hcd]; exact continuousOn_slice_snd hf hr
  have hc_r0 : ContinuousOn (fun θ => f r0 θ) (Set.uIcc c d) := by
    rw [Set.uIcc_of_le hcd]; exact continuousOn_slice_snd hf hr0
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hc_r.intervalIntegrable hc_r0.intervalIntegrable]
  have hbd : ∀ θ ∈ Set.uIoc c d, ‖f r θ - f r0 θ‖ ≤ ε / (d - c + 1) := by
    intro θ hθ
    rw [Set.uIoc_of_le hcd] at hθ
    have hq1 : (r, θ) ∈ Set.Icc a b ×ˢ Set.Icc c d := ⟨hr, ⟨hθ.1.le, hθ.2⟩⟩
    have hq2 : (r0, θ) ∈ Set.Icc a b ×ˢ Set.Icc c d := ⟨hr0, ⟨hθ.1.le, hθ.2⟩⟩
    have hd : dist (r, θ) (r0, θ) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hrr0
    exact (le_of_lt (by simpa [Real.dist_eq] using hdist (r, θ) hq1 (r0, θ) hq2 hd))
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at hnorm
  calc |∫ θ in c..d, (f r θ - f r0 θ)| ≤ ε / (d - c + 1) * (d - c) := hnorm
    _ < ε / (d - c + 1) * (d - c + 1) := by
        exact mul_lt_mul_of_pos_left (by linarith) (div_pos hε hlen_pos)
    _ = ε := div_mul_cancel₀ ε hlen_pos.ne'

private lemma setIntegral_ball2_eq {R R1 : ℝ} (hR1_pos : 0 < R1) (hR1 : R1 < R)
    {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h (ball2 R)) :
    ∫ p in ball2 R1, h p =
      ∫ r in (0 : ℝ)..R1, r * ∫ θ in (-Real.pi)..Real.pi, h (r * Real.cos θ, r * Real.sin θ) := by
  rw [← integral_indicator (isOpen_ball2 R1).measurableSet, ← integral_comp_polarCoord_symm]
  have hcongr : Set.EqOn
      (fun q : ℝ × ℝ => q.1 • (ball2 R1).indicator h (polarCoord.symm q))
      ((Set.Ioo (0 : ℝ) R1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ => q.1 * h (q.1 * Real.cos q.2, q.1 * Real.sin q.2)))
      polarCoord.target := by
    intro q hq
    have hq1 : 0 < q.1 := hq.1
    have hq2 : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
    have hsymm : polarCoord.symm q = (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := rfl
    have hmem_iff : polarCoord.symm q ∈ ball2 R1 ↔ q.1 < R1 := by
      rw [hsymm]
      change (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 < R1 ^ 2 ↔ q.1 < R1
      have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
        have := Real.sin_sq_add_cos_sq q.2; nlinarith
      rw [hsq, sq_lt_sq, abs_of_pos hq1, abs_of_pos hR1_pos]
    by_cases hlt : q.1 < R1
    · have h1 : polarCoord.symm q ∈ ball2 R1 := hmem_iff.mpr hlt
      have h2 : q ∈ Set.Ioo (0 : ℝ) R1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hq1, hlt⟩, hq2⟩
      dsimp only
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hsymm, smul_eq_mul]
    · have h1 : polarCoord.symm q ∉ ball2 R1 := fun hm => hlt (hmem_iff.mp hm)
      have h2 : q ∉ Set.Ioo (0 : ℝ) R1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun hm => hlt hm.1.2
      dsimp only
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hsub : Set.Ioo (0 : ℝ) R1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    Set.prod_mono (fun _ hx => hx.1) le_rfl
  rw [Set.inter_eq_right.mpr hsub]
  have hcont : ContinuousOn (fun q : ℝ × ℝ => q.1 * h (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Set.Icc (0 : ℝ) R1 ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hmap_cont : Continuous (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) :=
      (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
        (Set.Icc (0 : ℝ) R1 ×ˢ Set.Icc (-Real.pi) Real.pi) (ball2 R) := fun q hq =>
      polar_mem_ball2 hq.1.1 (lt_of_le_of_lt hq.1.2 hR1) q.2
    exact continuousOn_fst.mul (hh.comp hmap_cont.continuousOn hmaps)
  have hint : Integrable (fun q : ℝ × ℝ => q.1 * h (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      ((volume.restrict (Set.Ioo (0 : ℝ) R1)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  change ∫ q, q.1 * h (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
      ∂((volume.prod volume).restrict (Set.Ioo (0 : ℝ) R1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) = _
  rw [← Measure.prod_restrict, MeasureTheory.integral_prod _ hint]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR1_pos.le]
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_const_mul]

private lemma setIntegral_annulus_eq {R R' R1 : ℝ} (hR'_pos : 0 < R') (hR'1 : R' < R1) (hR1 : R1 < R)
    {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h (ball2 R)) :
    ∫ p in ball2 R1 \ ball2 R', h p =
      ∫ r in R'..R1, r * ∫ θ in (-Real.pi)..Real.pi, h (r * Real.cos θ, r * Real.sin θ) := by
  have hmeas : MeasurableSet (ball2 R1 \ ball2 R') :=
    (isOpen_ball2 R1).measurableSet.diff (isOpen_ball2 R').measurableSet
  rw [← integral_indicator hmeas, ← integral_comp_polarCoord_symm]
  have hcongr : Set.EqOn
      (fun q : ℝ × ℝ => q.1 • (ball2 R1 \ ball2 R').indicator h (polarCoord.symm q))
      ((Set.Ico R' R1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ => q.1 * h (q.1 * Real.cos q.2, q.1 * Real.sin q.2)))
      polarCoord.target := by
    intro q hq
    have hq1 : 0 < q.1 := hq.1
    have hq2 : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq.2
    have hsymm : polarCoord.symm q = (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := rfl
    have hmem_iff : polarCoord.symm q ∈ ball2 R1 \ ball2 R' ↔ R' ≤ q.1 ∧ q.1 < R1 := by
      rw [Set.mem_sdiff, hsymm]
      have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
        have := Real.sin_sq_add_cos_sq q.2; nlinarith
      change ((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 < R1 ^ 2 ∧
        ¬((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 < R' ^ 2)) ↔ R' ≤ q.1 ∧ q.1 < R1
      rw [hsq, sq_lt_sq, sq_lt_sq, abs_of_pos hq1, abs_of_pos (lt_trans hR'_pos hR'1),
        abs_of_pos hR'_pos, not_lt]
      exact and_comm
    by_cases hm : R' ≤ q.1 ∧ q.1 < R1
    · have h1 : polarCoord.symm q ∈ ball2 R1 \ ball2 R' := hmem_iff.mpr hm
      have h2 : q ∈ Set.Ico R' R1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hm, hq2⟩
      dsimp only
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hsymm, smul_eq_mul]
    · have h1 : polarCoord.symm q ∉ ball2 R1 \ ball2 R' := fun h => hm (hmem_iff.mp h)
      have h2 : q ∉ Set.Ico R' R1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hm h.1
      dsimp only
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setIntegral_indicator (measurableSet_Ico.prod measurableSet_Ioo)]
  have hsub : Set.Ico R' R1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    Set.prod_mono (fun _ hx => lt_of_lt_of_le hR'_pos hx.1) le_rfl
  rw [Set.inter_eq_right.mpr hsub]
  have hcont : ContinuousOn (fun q : ℝ × ℝ => q.1 * h (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      (Set.Icc R' R1 ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hmap_cont : Continuous (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) :=
      (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
        (Set.Icc R' R1 ×ˢ Set.Icc (-Real.pi) Real.pi) (ball2 R) := fun q hq =>
      polar_mem_ball2 (le_trans hR'_pos.le hq.1.1) (lt_of_le_of_lt hq.1.2 hR1) q.2
    exact continuousOn_fst.mul (hh.comp hmap_cont.continuousOn hmaps)
  have hint : Integrable (fun q : ℝ × ℝ => q.1 * h (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      ((volume.restrict (Set.Ico R' R1)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ioo_subset_Icc_self)
  change ∫ q, q.1 * h (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
      ∂((volume.prod volume).restrict (Set.Ico R' R1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) = _
  rw [← Measure.prod_restrict, MeasureTheory.integral_prod _ hint]
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR'1.le]
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_const_mul]

-- ============================================================================
-- Section 3: 1D Cauchy–Schwarz & elementary power inequality `(1+x)^m - 1 ≥ m(m-2)x²`
-- ============================================================================

private lemma cauchy_schwarz_interval {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ θ in a..b, f θ * g θ) ^ 2 ≤
      (∫ θ in a..b, (f θ) ^ 2) * (∫ θ in a..b, (g θ) ^ 2) := by
  let A : ℝ := ∫ θ in a..b, (g θ) ^ 2
  let B : ℝ := ∫ θ in a..b, f θ * g θ
  let C : ℝ := ∫ θ in a..b, (f θ) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ C + 2 * B * t + A * t ^ 2 := fun t => by
    have hnn : 0 ≤ ∫ θ in a..b, (f θ + t * g θ) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have hexp : ∀ θ : ℝ, (f θ + t * g θ) ^ 2 = (f θ) ^ 2 + (2 * t) * (f θ * g θ) + t ^ 2 * (g θ) ^ 2 :=
      fun _ => by ring
    simp_rw [hexp] at hnn
    have i1 : IntervalIntegrable (fun θ => (f θ) ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
    have i2 : IntervalIntegrable (fun θ => (2 * t) * (f θ * g θ)) volume a b :=
      (continuous_const.mul (hf.mul hg)).intervalIntegrable a b
    have i3 : IntervalIntegrable (fun θ => t ^ 2 * (g θ) ^ 2) volume a b :=
      (continuous_const.mul (hg.pow 2)).intervalIntegrable a b
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    dsimp [A, B, C]
    linarith
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [← hA_eq] at h1
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hcalc : C + 2 * B * (-(C + 1) / (2 * B)) + 0 * (-(C + 1) / (2 * B)) ^ 2 = -1 := by
        field_simp [h2B]; ring
      linarith
    rw [show (∫ θ in a..b, f θ * g θ) = B from rfl, hB0, zero_pow two_ne_zero]
    exact mul_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)) hA0
  · have hmin := hquad (-B / A)
    have hcalc : C + 2 * B * (-B / A) + A * (-B / A) ^ 2 = (C * A - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hcalc] at hmin
    have hnum : 0 ≤ C * A - B ^ 2 := by
      have := mul_nonneg hmin hA_pos.le
      rwa [div_mul_cancel₀ _ hA_pos.ne'] at this
    dsimp [A, B, C] at hnum
    linarith

private lemma rpow_sub_one_ge_sq {m x : ℝ} (hm : 2 < m) (hx : 0 < x) :
    m * (m - 2) * x ^ 2 ≤ (1 + x) ^ m - 1 := by
  have hbase_pos : ∀ t ∈ Set.Ici (0 : ℝ), 0 < 1 + t := fun t ht => by
    have : 0 ≤ t := ht; linarith
  have hd_rpow : ∀ (α t : ℝ), 0 < 1 + t →
      HasDerivAt (fun s : ℝ => (1 + s) ^ α) (α * (1 + t) ^ (α - 1)) t := fun α t ht => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).comp t h1
    simpa [Function.comp_def] using h2
  -- First show `(1 + x)^m - 1 ≥ m x + m(m-1)/2 x²` for all `m > 2`.
  have hquad_lb : ∀ t : ℝ, 0 ≤ t → m * t + m * (m - 1) / 2 * t ^ 2 ≤ (1 + t) ^ m - 1 := by
    let f1 : ℝ → ℝ := fun t => (1 + t) ^ (m - 1) - 1 - (m - 1) * t
    have hf1_d : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f1 ((m - 1) * ((1 + t) ^ (m - 2) - 1)) t := by
      intro t ht
      have h1 := hd_rpow (m - 1) t (hbase_pos t ht)
      have h2 : HasDerivAt (fun s : ℝ => (m - 1) * s) (m - 1) t := by
        simpa using (hasDerivAt_id t).const_mul (m - 1)
      have h3 := (h1.sub_const 1).sub h2
      have hv : (m - 1) * (1 + t) ^ (m - 1 - 1) - (m - 1) = (m - 1) * ((1 + t) ^ (m - 2) - 1) := by
        have : m - 1 - 1 = m - 2 := by ring
        rw [this]; ring
      rwa [hv] at h3
    have hf1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f1 t := by
      intro t ht
      have hmono : MonotoneOn f1 (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s hs => (hf1_d s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hf1_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' : 0 ≤ s := le_of_lt (by simpa using hs)
            rw [(hf1_d s hs').deriv]
            have hge1 : (1 : ℝ) ≤ (1 + s) ^ (m - 2) := Real.one_le_rpow (by linarith) (by linarith)
            exact mul_nonneg (by linarith) (by linarith))
      have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
      simpa [f1] using h0
    let f2 : ℝ → ℝ := fun t => (1 + t) ^ m - 1 - m * t - m * (m - 1) / 2 * t ^ 2
    have hf2_d : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f2 (m * f1 t) t := by
      intro t ht
      have h1 := hd_rpow m t (hbase_pos t ht)
      have h2 : HasDerivAt (fun s : ℝ => m * s) m t := by simpa using (hasDerivAt_id t).const_mul m
      have h3 : HasDerivAt (fun s : ℝ => m * (m - 1) / 2 * s ^ 2) (m * (m - 1) * t) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul (m * (m - 1) / 2)
        have hv : m * (m - 1) / 2 * ((2 : ℕ) * t ^ (2 - 1)) = m * (m - 1) * t := by norm_num; ring
        rwa [hv] at hp
      have h4 := ((h1.sub_const 1).sub h2).sub h3
      have hv : m * (1 + t) ^ (m - 1) - m - m * (m - 1) * t = m * f1 t := by dsimp [f1]; ring
      rwa [hv] at h4
    intro t ht
    have hmono : MonotoneOn f2 (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s hs => (hf2_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hf2_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : 0 ≤ s := le_of_lt (by simpa using hs)
          rw [(hf2_d s hs').deriv]
          exact mul_nonneg (by linarith) (hf1_nn s hs'))
    have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
    dsimp [f2] at h0
    simp only [add_zero, Real.one_rpow, sub_self, mul_zero, zero_pow two_ne_zero] at h0
    linarith
  by_cases hm3 : m ≤ 3
  · have hq := hquad_lb x hx.le
    have h1 : 0 ≤ m * x := mul_nonneg (by linarith) hx.le
    have h2 : 0 ≤ (m * (3 - m) / 2) * x ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg x)
    linarith
  · push Not at hm3
    -- For `m > 3`, prove cubic bound `(1+x)^m - 1 ≥ m x + m(m-1)/2 x² + m(m-1)(m-2)/6 x³`.
    let g1 : ℝ → ℝ := fun t => (1 + t) ^ (m - 2) - 1 - (m - 2) * t
    have hg1_d : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g1 ((m - 2) * ((1 + t) ^ (m - 3) - 1)) t := by
      intro t ht
      have h1 := hd_rpow (m - 2) t (hbase_pos t ht)
      have h2 : HasDerivAt (fun s : ℝ => (m - 2) * s) (m - 2) t := by
        simpa using (hasDerivAt_id t).const_mul (m - 2)
      have h3 := (h1.sub_const 1).sub h2
      have hv : (m - 2) * (1 + t) ^ (m - 2 - 1) - (m - 2) = (m - 2) * ((1 + t) ^ (m - 3) - 1) := by
        have : m - 2 - 1 = m - 3 := by ring
        rw [this]; ring
      rwa [hv] at h3
    have hg1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g1 t := by
      intro t ht
      have hmono : MonotoneOn g1 (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s hs => (hg1_d s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hg1_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' : 0 ≤ s := le_of_lt (by simpa using hs)
            rw [(hg1_d s hs').deriv]
            have hge1 : (1 : ℝ) ≤ (1 + s) ^ (m - 3) := Real.one_le_rpow (by linarith) (by linarith)
            exact mul_nonneg (by linarith) (by linarith))
      have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
      simpa [g1] using h0
    let g2 : ℝ → ℝ := fun t => (1 + t) ^ (m - 1) - 1 - (m - 1) * t - (m - 1) * (m - 2) / 2 * t ^ 2
    have hg2_d : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g2 ((m - 1) * g1 t) t := by
      intro t ht
      have h1 := hd_rpow (m - 1) t (hbase_pos t ht)
      have h2 : HasDerivAt (fun s : ℝ => (m - 1) * s) (m - 1) t := by
        simpa using (hasDerivAt_id t).const_mul (m - 1)
      have h3 : HasDerivAt (fun s : ℝ => (m - 1) * (m - 2) / 2 * s ^ 2) ((m - 1) * (m - 2) * t) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul ((m - 1) * (m - 2) / 2)
        have hv : (m - 1) * (m - 2) / 2 * ((2 : ℕ) * t ^ (2 - 1)) = (m - 1) * (m - 2) * t := by norm_num; ring
        rwa [hv] at hp
      have h4 := ((h1.sub_const 1).sub h2).sub h3
      have hv : (m - 1) * (1 + t) ^ (m - 1 - 1) - (m - 1) - (m - 1) * (m - 2) * t = (m - 1) * g1 t := by
        have : m - 1 - 1 = m - 2 := by ring
        rw [this]; dsimp [g1]; ring
      rwa [hv] at h4
    have hg2_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g2 t := by
      intro t ht
      have hmono : MonotoneOn g2 (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s hs => (hg2_d s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hg2_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' : 0 ≤ s := le_of_lt (by simpa using hs)
            rw [(hg2_d s hs').deriv]
            exact mul_nonneg (by linarith) (hg1_nn s hs'))
      have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
      dsimp [g2] at h0
      simp only [add_zero, Real.one_rpow, sub_self, mul_zero, zero_pow two_ne_zero] at h0
      exact h0
    let g3 : ℝ → ℝ := fun t =>
      (1 + t) ^ m - 1 - m * t - m * (m - 1) / 2 * t ^ 2 - m * (m - 1) * (m - 2) / 6 * t ^ 3
    have hg3_d : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g3 (m * g2 t) t := by
      intro t ht
      have h1 := hd_rpow m t (hbase_pos t ht)
      have h2 : HasDerivAt (fun s : ℝ => m * s) m t := by simpa using (hasDerivAt_id t).const_mul m
      have h3 : HasDerivAt (fun s : ℝ => m * (m - 1) / 2 * s ^ 2) (m * (m - 1) * t) t := by
        have hp := (hasDerivAt_pow 2 t).const_mul (m * (m - 1) / 2)
        have hv : m * (m - 1) / 2 * ((2 : ℕ) * t ^ (2 - 1)) = m * (m - 1) * t := by norm_num; ring
        rwa [hv] at hp
      have h4 : HasDerivAt (fun s : ℝ => m * (m - 1) * (m - 2) / 6 * s ^ 3)
          (m * (m - 1) * (m - 2) / 2 * t ^ 2) t := by
        have hp := (hasDerivAt_pow 3 t).const_mul (m * (m - 1) * (m - 2) / 6)
        have hv : m * (m - 1) * (m - 2) / 6 * ((3 : ℕ) * t ^ (3 - 1)) =
            m * (m - 1) * (m - 2) / 2 * t ^ 2 := by norm_num; ring
        rwa [hv] at hp
      have h5 := (((h1.sub_const 1).sub h2).sub h3).sub h4
      have hv : m * (1 + t) ^ (m - 1) - m - m * (m - 1) * t - m * (m - 1) * (m - 2) / 2 * t ^ 2 =
          m * g2 t := by dsimp [g2]; ring
      rwa [hv] at h5
    have hg3_nn : 0 ≤ g3 x := by
      have hmono : MonotoneOn g3 (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s hs => (hg3_d s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hg3_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' : 0 ≤ s := le_of_lt (by simpa using hs)
            rw [(hg3_d s hs').deriv]
            exact mul_nonneg (by linarith) (hg2_nn s hs'))
      have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx.le hx.le
      dsimp [g3] at h0
      simp only [add_zero, Real.one_rpow, sub_self, mul_zero, zero_pow two_ne_zero,
        zero_pow (by norm_num : (3 : ℕ) ≠ 0)] at h0
      exact h0
    dsimp [g3] at hg3_nn
    have hdisc : 0 ≤ (m - 1) * (m - 2) * x ^ 2 - 3 * (m - 3) * x + 6 := by
      have hpos : 0 < 4 * (m - 1) * (m - 2) := by nlinarith
      have hid : 4 * (m - 1) * (m - 2) * ((m - 1) * (m - 2) * x ^ 2 - 3 * (m - 3) * x + 6) =
          (2 * (m - 1) * (m - 2) * x - 3 * (m - 3)) ^ 2 + 3 * (5 * (m - 3) ^ 2 + 24 * (m - 3) + 16) := by
        ring
      have hsum_pos : 0 ≤ (2 * (m - 1) * (m - 2) * x - 3 * (m - 3)) ^ 2 +
          3 * (5 * (m - 3) ^ 2 + 24 * (m - 3) + 16) := by nlinarith [sq_nonneg (2 * (m - 1) * (m - 2) * x - 3 * (m - 3)), sq_nonneg (m - 3)]
      nlinarith
    have hdiff : m * x + m * (m - 1) / 2 * x ^ 2 + m * (m - 1) * (m - 2) / 6 * x ^ 3 - m * (m - 2) * x ^ 2 =
        (m * x / 6) * ((m - 1) * (m - 2) * x ^ 2 - 3 * (m - 3) * x + 6) := by ring
    have hmx : 0 ≤ m * x / 6 := by positivity
    nlinarith [mul_nonneg hmx hdisc]

-- ============================================================================
-- Section 4: 2D Almgren frequency monotonicity & Caccioppoli with `C = 1/2`
-- ============================================================================

private lemma caccioppoli_half_sub {R R' R1 : ℝ} (hR'_pos : 0 < R') (hR'1 : R' < R1) (hR1 : R1 < R)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (ball2 R)) (hharm : ∀ p ∈ ball2 R, laplacian u p = 0) :
    ∫ p in ball2 R', gradSq u p ≤
      (1 / 2 / (R1 - R') ^ 2) * ∫ p in ball2 R1 \ ball2 R', (u p) ^ 2 := by
  set R2 : ℝ := (R1 + R) / 2
  have hR12 : R1 < R2 := by dsimp [R2]; linarith
  have hR2 : R2 < R := by dsimp [R2]; linarith
  have hR2_pos : 0 < R2 := by linarith
  have hM : IsOpen (ball2 R) := isOpen_ball2 R
  have hux : ContDiffOn ℝ ∞ (dx u) (ball2 R) := contDiffOn_dx hM hu
  have huy : ContDiffOn ℝ ∞ (dy u) (ball2 R) := contDiffOn_dy hM hu
  have huxx : ContDiffOn ℝ ∞ (dx (dx u)) (ball2 R) := contDiffOn_dx hM hux
  have huxy : ContDiffOn ℝ ∞ (dy (dx u)) (ball2 R) := contDiffOn_dy hM hux
  have huyx : ContDiffOn ℝ ∞ (dx (dy u)) (ball2 R) := contDiffOn_dx hM huy
  have huyy : ContDiffOn ℝ ∞ (dy (dy u)) (ball2 R) := contDiffOn_dy hM huy
  let γ : ℝ → ℝ → ℝ × ℝ := fun r θ => (r * Real.cos θ, r * Real.sin θ)
  let U : ℝ → ℝ → ℝ := fun r θ => u (γ r θ)
  let Ur : ℝ → ℝ → ℝ := fun r θ => Real.cos θ * dx u (γ r θ) + Real.sin θ * dy u (γ r θ)
  let Uθ : ℝ → ℝ → ℝ := fun r θ => (-r * Real.sin θ) * dx u (γ r θ) + (r * Real.cos θ) * dy u (γ r θ)
  -- Helper derivatives of `U`, `Ur`, `Uθ` on `[0, R2] × ℝ`.
  have hU_r : ∀ r θ : ℝ, 0 ≤ r → r ≤ R2 → HasDerivAt (fun s => U s θ) (Ur r θ) r :=
    fun r θ hr0 hr2 => hasDerivAt_polar_r hu hr0 (lt_of_le_of_lt hr2 hR2) θ
  have hU_θ : ∀ r θ : ℝ, 0 ≤ r → r ≤ R2 → HasDerivAt (fun φ => U r φ) (Uθ r θ) θ :=
    fun r θ hr0 hr2 => hasDerivAt_polar_θ hu hr0 (lt_of_le_of_lt hr2 hR2) θ
  let rUr_r : ℝ → ℝ → ℝ := fun r θ =>
    Ur r θ + r * (Real.cos θ * (Real.cos θ * dx (dx u) (γ r θ) + Real.sin θ * dy (dx u) (γ r θ)) +
      Real.sin θ * (Real.cos θ * dx (dy u) (γ r θ) + Real.sin θ * dy (dy u) (γ r θ)))
  have hrUr_r : ∀ r θ : ℝ, 0 ≤ r → r ≤ R2 → HasDerivAt (fun s => s * Ur s θ) (rUr_r r θ) r := by
    intro r θ hr0 hr2
    have h1 := hasDerivAt_polar_r hux hr0 (lt_of_le_of_lt hr2 hR2) θ
    have h2 := hasDerivAt_polar_r huy hr0 (lt_of_le_of_lt hr2 hR2) θ
    have hUr_d : HasDerivAt (fun s => Ur s θ)
        (Real.cos θ * (Real.cos θ * dx (dx u) (γ r θ) + Real.sin θ * dy (dx u) (γ r θ)) +
         Real.sin θ * (Real.cos θ * dx (dy u) (γ r θ) + Real.sin θ * dy (dy u) (γ r θ))) r :=
      (h1.const_mul (Real.cos θ)).add (h2.const_mul (Real.sin θ))
    have hfull := (hasDerivAt_id' r).mul hUr_d
    have hv : 1 * Ur r θ + r * (Real.cos θ * (Real.cos θ * dx (dx u) (γ r θ) + Real.sin θ * dy (dx u) (γ r θ)) +
        Real.sin θ * (Real.cos θ * dx (dy u) (γ r θ) + Real.sin θ * dy (dy u) (γ r θ))) = rUr_r r θ := by
      dsimp [rUr_r]; ring
    rwa [hv] at hfull
  let Uθ_θ : ℝ → ℝ → ℝ := fun r θ =>
    -r * (Real.cos θ * dx u (γ r θ) + Real.sin θ * dy u (γ r θ)) +
    (-r * Real.sin θ) * ((-r * Real.sin θ) * dx (dx u) (γ r θ) + (r * Real.cos θ) * dy (dx u) (γ r θ)) +
    (r * Real.cos θ) * ((-r * Real.sin θ) * dx (dy u) (γ r θ) + (r * Real.cos θ) * dy (dy u) (γ r θ))
  have hUθ_θ : ∀ r θ : ℝ, 0 ≤ r → r ≤ R2 → HasDerivAt (fun φ => Uθ r φ) (Uθ_θ r θ) θ := by
    intro r θ hr0 hr2
    have h1 := hasDerivAt_polar_θ hux hr0 (lt_of_le_of_lt hr2 hR2) θ
    have h2 := hasDerivAt_polar_θ huy hr0 (lt_of_le_of_lt hr2 hR2) θ
    have ha : HasDerivAt (fun φ : ℝ => -r * Real.sin φ) (-r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul (-r)
    have hb : HasDerivAt (fun φ : ℝ => r * Real.cos φ) (-r * Real.sin θ) θ := by
      have h := (Real.hasDerivAt_cos θ).const_mul r
      have hv : r * -Real.sin θ = -r * Real.sin θ := by ring
      rwa [hv] at h
    have hfull := (ha.mul h1).add (hb.mul h2)
    have hv : -r * Real.cos θ * dx u (γ r θ) +
        -r * Real.sin θ * (-r * Real.sin θ * dx (dx u) (γ r θ) + r * Real.cos θ * dy (dx u) (γ r θ)) +
        (-r * Real.sin θ * dy u (γ r θ) +
        r * Real.cos θ * (-r * Real.sin θ * dx (dy u) (γ r θ) + r * Real.cos θ * dy (dy u) (γ r θ))) =
        Uθ_θ r θ := by
      dsimp [Uθ_θ]; ring
    rwa [hv] at hfull
  -- Polar harmonicity: `r * rUr_r r θ + Uθ_θ r θ = 0`.
  have hpolar_lap : ∀ r θ : ℝ, 0 ≤ r → r ≤ R2 → r * rUr_r r θ + Uθ_θ r θ = 0 := by
    intro r θ hr0 hr2
    have hm : γ r θ ∈ ball2 R := polar_mem_ball2 hr0 (lt_of_le_of_lt hr2 hR2) θ
    have hlap : dx (dx u) (γ r θ) + dy (dy u) (γ r θ) = 0 := hharm (γ r θ) hm
    have hsym : dx (dy u) (γ r θ) = dy (dx u) (γ r θ) := dx_dy_eq_dy_dx hM hu hm
    have hsc := Real.sin_sq_add_cos_sq θ
    dsimp [rUr_r, Ur, Uθ_θ]
    rw [hsym]
    linear_combination (r ^ 2 * (dx (dx u) (γ r θ) + dy (dy u) (γ r θ))) * hsc + r ^ 2 * hlap
  -- Mixed polar derivative: `∂_r(Uθ) = ∂_θ(Ur)`.
  let U_rθ : ℝ → ℝ → ℝ := fun r θ =>
    (-Real.sin θ * dx u (γ r θ) + Real.cos θ * dy u (γ r θ)) +
    r * (-Real.sin θ * (Real.cos θ * dx (dx u) (γ r θ) + Real.sin θ * dy (dx u) (γ r θ)) +
      Real.cos θ * (Real.cos θ * dx (dy u) (γ r θ) + Real.sin θ * dy (dy u) (γ r θ)))
  have hUθ_r : ∀ r θ : ℝ, 0 ≤ r → r ≤ R2 → HasDerivAt (fun s => Uθ s θ) (U_rθ r θ) r := by
    intro r θ hr0 hr2
    have h1 := hasDerivAt_polar_r hux hr0 (lt_of_le_of_lt hr2 hR2) θ
    have h2 := hasDerivAt_polar_r huy hr0 (lt_of_le_of_lt hr2 hR2) θ
    have ha : HasDerivAt (fun s : ℝ => -s * Real.sin θ) (-Real.sin θ) r := by
      simpa using (hasDerivAt_id r).neg.mul_const (Real.sin θ)
    have hb : HasDerivAt (fun s : ℝ => s * Real.cos θ) (Real.cos θ) r := by
      simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
    have hfull := (ha.mul h1).add (hb.mul h2)
    have hv : -Real.sin θ * dx u (γ r θ) +
        -r * Real.sin θ * (Real.cos θ * dx (dx u) (γ r θ) + Real.sin θ * dy (dx u) (γ r θ)) +
        (Real.cos θ * dy u (γ r θ) +
        r * Real.cos θ * (Real.cos θ * dx (dy u) (γ r θ) + Real.sin θ * dy (dy u) (γ r θ))) =
        U_rθ r θ := by dsimp [U_rθ]; ring
    rwa [hv] at hfull
  have hUr_θ : ∀ r θ : ℝ, 0 ≤ r → r ≤ R2 → HasDerivAt (fun φ => Ur r φ) (U_rθ r θ) θ := by
    intro r θ hr0 hr2
    have hm : γ r θ ∈ ball2 R := polar_mem_ball2 hr0 (lt_of_le_of_lt hr2 hR2) θ
    have hsym : dx (dy u) (γ r θ) = dy (dx u) (γ r θ) := dx_dy_eq_dy_dx hM hu hm
    have h1 := hasDerivAt_polar_θ hux hr0 (lt_of_le_of_lt hr2 hR2) θ
    have h2 := hasDerivAt_polar_θ huy hr0 (lt_of_le_of_lt hr2 hR2) θ
    have hfull := ((Real.hasDerivAt_cos θ).mul h1).add ((Real.hasDerivAt_sin θ).mul h2)
    have hv : -Real.sin θ * dx u (γ r θ) +
        Real.cos θ * (-r * Real.sin θ * dx (dx u) (γ r θ) + r * Real.cos θ * dy (dx u) (γ r θ)) +
        (Real.cos θ * dy u (γ r θ) +
        Real.sin θ * (-r * Real.sin θ * dx (dy u) (γ r θ) + r * Real.cos θ * dy (dy u) (γ r θ))) =
        U_rθ r θ := by dsimp [U_rθ]; rw [hsym]; ring
    rwa [hv] at hfull
  -- Continuity of polar expressions on `[a, b] × [-π, π]` for `[a, b] ⊆ [0, R2]`.
  have hγ_cont : Continuous (fun q : ℝ × ℝ => γ q.1 q.2) :=
    (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
  have hmaps_rect : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R2 →
      Set.MapsTo (fun q : ℝ × ℝ => γ q.1 q.2) (Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi) (ball2 R) := by
    intro a b ha hab hb q hq
    have hq1 := hq.1
    rw [Set.uIcc_of_le hab] at hq1
    exact polar_mem_ball2 (le_trans ha hq1.1) (lt_of_le_of_lt (le_trans hq1.2 hb) hR2) q.2
  have hcont_c : ∀ {a b : ℝ}, ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2)
      (Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hcont_s : ∀ {a b : ℝ}, ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2)
      (Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hcont_U : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R2 →
      ContinuousOn (fun q : ℝ × ℝ => U q.1 q.2) (Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
    fun ha hab hb => hu.continuousOn.comp hγ_cont.continuousOn (hmaps_rect _ _ ha hab hb)
  have hcont_Ur : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R2 →
      ContinuousOn (fun q : ℝ × ℝ => Ur q.1 q.2) (Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
    fun ha hab hb =>
      (hcont_c.mul (hux.continuousOn.comp hγ_cont.continuousOn (hmaps_rect _ _ ha hab hb))).add
        (hcont_s.mul (huy.continuousOn.comp hγ_cont.continuousOn (hmaps_rect _ _ ha hab hb)))
  have hcont_Uθ : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R2 →
      ContinuousOn (fun q : ℝ × ℝ => Uθ q.1 q.2) (Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
    fun ha hab hb =>
      ((continuousOn_fst.neg.mul hcont_s).mul (hux.continuousOn.comp hγ_cont.continuousOn (hmaps_rect _ _ ha hab hb))).add
        ((continuousOn_fst.mul hcont_c).mul (huy.continuousOn.comp hγ_cont.continuousOn (hmaps_rect _ _ ha hab hb)))
  have hcont_Uθ_θ : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R2 →
      ContinuousOn (fun q : ℝ × ℝ => Uθ_θ q.1 q.2) (Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi) := by
    intro a b ha hab hb
    have hm := hmaps_rect a b ha hab hb
    have hx_c := hux.continuousOn.comp hγ_cont.continuousOn hm
    have hy_c := huy.continuousOn.comp hγ_cont.continuousOn hm
    have hxx_c := huxx.continuousOn.comp hγ_cont.continuousOn hm
    have hxy_c := huxy.continuousOn.comp hγ_cont.continuousOn hm
    have hyx_c := huyx.continuousOn.comp hγ_cont.continuousOn hm
    have hyy_c := huyy.continuousOn.comp hγ_cont.continuousOn hm
    have t1 := continuousOn_fst.neg.mul ((hcont_c.mul hx_c).add (hcont_s.mul hy_c))
    have t2 := (continuousOn_fst.neg.mul hcont_s).mul
      (((continuousOn_fst.neg.mul hcont_s).mul hxx_c).add ((continuousOn_fst.mul hcont_c).mul hxy_c))
    have t3 := (continuousOn_fst.mul hcont_c).mul
      (((continuousOn_fst.neg.mul hcont_s).mul hyx_c).add ((continuousOn_fst.mul hcont_c).mul hyy_c))
    exact (t1.add t2).add t3
  have hcont_Urθ : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R2 →
      ContinuousOn (fun q : ℝ × ℝ => U_rθ q.1 q.2) (Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi) := by
    intro a b ha hab hb
    have hm := hmaps_rect a b ha hab hb
    have hx_c := hux.continuousOn.comp hγ_cont.continuousOn hm
    have hy_c := huy.continuousOn.comp hγ_cont.continuousOn hm
    have hxx_c := huxx.continuousOn.comp hγ_cont.continuousOn hm
    have hxy_c := huxy.continuousOn.comp hγ_cont.continuousOn hm
    have hyx_c := huyx.continuousOn.comp hγ_cont.continuousOn hm
    have hyy_c := huyy.continuousOn.comp hγ_cont.continuousOn hm
    have t1 := (hcont_s.neg.mul hx_c).add (hcont_c.mul hy_c)
    have t2 := continuousOn_fst.mul
      (((hcont_s.neg).mul ((hcont_c.mul hxx_c).add (hcont_s.mul hxy_c))).add
        (hcont_c.mul ((hcont_c.mul hyx_c).add (hcont_s.mul hyy_c))))
    exact t1.add t2
  -- Step 1: 2D Rellich identity `∫_{-π}^π (r Ur)² = ∫_{-π}^π Uθ²` for all `r ∈ [0, R2]`.
  have hrellich : ∀ r : ℝ, 0 ≤ r → r ≤ R2 →
      ∫ θ in (-Real.pi)..Real.pi, (r * Ur r θ) ^ 2 = ∫ θ in (-Real.pi)..Real.pi, (Uθ r θ) ^ 2 := by
    intro r hr0 hr2
    let K : ℝ → ℝ → ℝ := fun s θ => -2 * (Ur s θ * Uθ_θ s θ + Uθ s θ * U_rθ s θ)
    have hK_cont : ContinuousOn (fun q : ℝ × ℝ => K q.1 q.2) (Set.uIcc 0 r ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
      continuousOn_const.mul
        (((hcont_Ur le_rfl hr0 hr2).mul (hcont_Uθ_θ le_rfl hr0 hr2)).add
          ((hcont_Uθ le_rfl hr0 hr2).mul (hcont_Urθ le_rfl hr0 hr2)))
    have hK_r : ∀ s θ : ℝ, 0 ≤ s → s ≤ r →
        HasDerivAt (fun t => (t * Ur t θ) ^ 2 - (Uθ t θ) ^ 2) (K s θ) s := by
      intro s θ hs0 hsr
      have hs2 : s ≤ R2 := le_trans hsr hr2
      have hd1 : HasDerivAt (fun t => (t * Ur t θ) ^ 2) (2 * (s * Ur s θ) * rUr_r s θ) s := by
        have h := (hasDerivAt_pow 2 (s * Ur s θ)).comp s (hrUr_r s θ hs0 hs2)
        have hv : ((2 : ℕ) * (s * Ur s θ) ^ (2 - 1)) * rUr_r s θ = 2 * (s * Ur s θ) * rUr_r s θ := by
          norm_num
        rwa [hv] at h
      have hd2 : HasDerivAt (fun t => (Uθ t θ) ^ 2) (2 * Uθ s θ * U_rθ s θ) s := by
        have h := (hasDerivAt_pow 2 (Uθ s θ)).comp s (hUθ_r s θ hs0 hs2)
        have hv : ((2 : ℕ) * (Uθ s θ) ^ (2 - 1)) * U_rθ s θ = 2 * Uθ s θ * U_rθ s θ := by
          norm_num
        rwa [hv] at h
      have hsub := hd1.sub hd2
      have hlap := hpolar_lap s θ hs0 hs2
      have hv : 2 * (s * Ur s θ) * rUr_r s θ - 2 * Uθ s θ * U_rθ s θ = K s θ := by
        dsimp [K]
        linear_combination (2 * Ur s θ) * hlap
      rwa [hv] at hsub
    have hK_θ : ∀ s θ : ℝ, 0 ≤ s → s ≤ r →
        HasDerivAt (fun φ => -2 * (Ur s φ * Uθ s φ)) (K s θ) θ := by
      intro s θ hs0 hsr
      have hs2 : s ≤ R2 := le_trans hsr hr2
      have hprod := ((hUr_θ s θ hs0 hs2).mul (hUθ_θ s θ hs0 hs2)).const_mul (-2)
      have hv : -2 * (U_rθ s θ * Uθ s θ + Ur s θ * Uθ_θ s θ) = K s θ := by dsimp [K]; ring
      rwa [hv] at hprod
    have hswap := intervalIntegral_swap_of_continuousOn hr0 (by linarith [Real.pi_pos]) hK_cont
    have hLHS0 : (∫ s in (0 : ℝ)..r, ∫ θ in (-Real.pi)..Real.pi, K s θ) = 0 := by
      have hin : ∀ s ∈ Set.uIcc (0 : ℝ) r, (∫ θ in (-Real.pi)..Real.pi, K s θ) = 0 := by
        intro s hs
        rw [Set.uIcc_of_le hr0] at hs
        have hc := continuousOn_slice_snd hK_cont (by rwa [Set.uIcc_of_le hr0])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hK_θ s θ hs.1 hs.2) hc.intervalIntegrable]
        simp [Ur, Uθ, γ, Real.cos_neg, Real.sin_neg, Real.sin_pi]
      rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_zero]
    have hRHS_eq : (∫ θ in (-Real.pi)..Real.pi, ∫ s in (0 : ℝ)..r, K s θ) =
        (∫ θ in (-Real.pi)..Real.pi, (r * Ur r θ) ^ 2) - ∫ θ in (-Real.pi)..Real.pi, (Uθ r θ) ^ 2 := by
      have hin : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
          (∫ s in (0 : ℝ)..r, K s θ) = (r * Ur r θ) ^ 2 - (Uθ r θ) ^ 2 := by
        intro θ hθ
        have hc := continuousOn_slice_fst hK_cont hθ
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by
          rw [Set.uIcc_of_le hr0] at hs; exact hK_r s θ hs.1 hs.2) hc.intervalIntegrable]
        simp [Uθ]
      rw [intervalIntegral.integral_congr hin]
      have h1 : IntervalIntegrable (fun θ => (r * Ur r θ) ^ 2) volume (-Real.pi) Real.pi :=
        ((continuousOn_const.mul (continuousOn_slice_snd (hcont_Ur le_rfl hr0 hr2)
          (by rw [Set.uIcc_of_le hr0]; exact ⟨hr0, le_rfl⟩))).pow 2).intervalIntegrable
      have h2 : IntervalIntegrable (fun θ => (Uθ r θ) ^ 2) volume (-Real.pi) Real.pi :=
        ((continuousOn_slice_snd (hcont_Uθ le_rfl hr0 hr2)
          (by rw [Set.uIcc_of_le hr0]; exact ⟨hr0, le_rfl⟩)).pow 2).intervalIntegrable
      exact intervalIntegral.integral_sub h1 h2
    linarith
  -- Polar gradient identity: `r² * gradSq u (γ r θ) = (r Ur)² + Uθ²`.
  have hgrad_polar : ∀ r θ : ℝ, r ^ 2 * gradSq u (γ r θ) = (r * Ur r θ) ^ 2 + (Uθ r θ) ^ 2 := fun r θ => by
    unfold gradSq; dsimp [Ur, Uθ]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination (r ^ 2 * (dx u (γ r θ) ^ 2 + dy u (γ r θ) ^ 2)) * hsc.symm
  -- Hence for `r ∈ (0, R2]`, `r * ∫ gradSq = 2 * r * ∫ Ur²`.
  have hgrad_int_eq : ∀ r : ℝ, 0 < r → r ≤ R2 →
      r * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ r θ) =
        2 * r * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2 := by
    intro r hr0 hr2
    have h1 : r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ r θ) =
        2 * r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      simp_rw [hgrad_polar]
      have i1 : IntervalIntegrable (fun θ => (r * Ur r θ) ^ 2) volume (-Real.pi) Real.pi :=
        ((continuousOn_const.mul (continuousOn_slice_snd (hcont_Ur le_rfl hr0.le hr2)
          (by rw [Set.uIcc_of_le hr0.le]; exact ⟨hr0.le, le_rfl⟩))).pow 2).intervalIntegrable
      have i2 : IntervalIntegrable (fun θ => (Uθ r θ) ^ 2) volume (-Real.pi) Real.pi :=
        ((continuousOn_slice_snd (hcont_Uθ le_rfl hr0.le hr2)
          (by rw [Set.uIcc_of_le hr0.le]; exact ⟨hr0.le, le_rfl⟩)).pow 2).intervalIntegrable
      rw [intervalIntegral.integral_add i1 i2, ← hrellich r hr0.le hr2]
      have hsq : ∀ θ : ℝ, (r * Ur r θ) ^ 2 = r ^ 2 * (Ur r θ) ^ 2 := fun _ => by ring
      simp_rw [hsq, intervalIntegral.integral_const_mul]
      ring
    have hr_ne : r ≠ 0 := hr0.ne'
    have h2 : r * (r * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ r θ)) =
        r * (2 * r * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2) := by
      linarith [show r * (r * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ r θ)) =
          r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ r θ) by ring,
        show r * (2 * r * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2) =
          2 * r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2 by ring]
    exact mul_left_cancel₀ hr_ne h2
  -- Define `E(r)` and `F(r)`.
  let E : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ)
  let F : ℝ → ℝ := fun r => ∫ θ in (-Real.pi)..Real.pi, (U r θ) ^ 2
  -- Step 2: 2D Green identity `E r = ∫_{-π}^π r * U r θ * Ur r θ` for all `r ∈ (0, R2]`.
  have hgreen_diff : ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ R2 →
      (∫ s in a..r, s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ)) =
        (∫ θ in (-Real.pi)..Real.pi, r * U r θ * Ur r θ) -
        (∫ θ in (-Real.pi)..Real.pi, a * U a θ * Ur a θ) := by
    intro a r ha har hr2
    let H : ℝ → ℝ → ℝ := fun s θ => s * gradSq u (γ s θ) - s⁻¹ * (Uθ s θ ^ 2 + U s θ * Uθ_θ s θ)
    have hgrad_cont : ContinuousOn (fun q : ℝ × ℝ => gradSq u (γ q.1 q.2))
        (Set.uIcc a r ×ˢ Set.uIcc (-Real.pi) Real.pi) := by
      have hm := hmaps_rect a r ha.le har hr2
      exact ((hux.continuousOn.comp hγ_cont.continuousOn hm).pow 2).add
        ((huy.continuousOn.comp hγ_cont.continuousOn hm).pow 2)
    have hinv_cont : ContinuousOn (fun q : ℝ × ℝ => q.1⁻¹)
        (Set.uIcc a r ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
      continuousOn_fst.inv₀ (fun q hq => by
        have hq1 := hq.1; rw [Set.uIcc_of_le har] at hq1; exact (lt_of_lt_of_le ha hq1.1).ne')
    have hH_cont : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2)
        (Set.uIcc a r ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
      (continuousOn_fst.mul hgrad_cont).sub
        (hinv_cont.mul (((hcont_Uθ ha.le har hr2).pow 2).add
          ((hcont_U ha.le har hr2).mul (hcont_Uθ_θ ha.le har hr2))))
    have hH_r : ∀ s θ : ℝ, a ≤ s → s ≤ r →
        HasDerivAt (fun t => t * U t θ * Ur t θ) (H s θ) s := by
      intro s θ has hsr
      have hs0 : 0 < s := lt_of_lt_of_le ha has
      have hs2 : s ≤ R2 := le_trans hsr hr2
      have h1 : HasDerivAt (fun t => U t θ * (t * Ur t θ))
          (Ur s θ * (s * Ur s θ) + U s θ * rUr_r s θ) s :=
        (hU_r s θ hs0.le hs2).mul (hrUr_r s θ hs0.le hs2)
      have hrew : (fun t => t * U t θ * Ur t θ) = fun t => U t θ * (t * Ur t θ) := by
        ext t; ring
      rw [hrew]
      have hlap := hpolar_lap s θ hs0.le hs2
      have hgp := hgrad_polar s θ
      have hv : Ur s θ * (s * Ur s θ) + U s θ * rUr_r s θ = H s θ := by
        dsimp [H]
        have hs_ne : s ≠ 0 := hs0.ne'
        field_simp [hs_ne]
        linear_combination (U s θ) * hlap + hgp.symm
      rwa [hv] at h1
    have hswap := intervalIntegral_swap_of_continuousOn har (by linarith [Real.pi_pos]) hH_cont
    have hLHS_eq : (∫ s in a..r, ∫ θ in (-Real.pi)..Real.pi, H s θ) =
        ∫ s in a..r, s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ) := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le har] at hs
      have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
      have hs2 : s ≤ R2 := le_trans hs.2 hr2
      have hs_u : s ∈ Set.uIcc a r := by rw [Set.uIcc_of_le har]; exact hs
      have h1 : IntervalIntegrable (fun θ => s * gradSq u (γ s θ)) volume (-Real.pi) Real.pi :=
        (continuousOn_const.mul (continuousOn_slice_snd (f := fun t θ => gradSq u (γ t θ)) hgrad_cont hs_u)).intervalIntegrable
      have h2 : IntervalIntegrable (fun θ => s⁻¹ * (Uθ s θ ^ 2 + U s θ * Uθ_θ s θ)) volume (-Real.pi) Real.pi := by
        have hc : ContinuousOn (fun θ => s⁻¹ * (Uθ s θ ^ 2 + U s θ * Uθ_θ s θ)) (Set.uIcc (-Real.pi) Real.pi) :=
          continuousOn_const.mul
            (((continuousOn_slice_snd (hcont_Uθ ha.le har hr2) (by rw [Set.uIcc_of_le har]; exact hs)).pow 2).add
              ((continuousOn_slice_snd (hcont_U ha.le har hr2) (by rw [Set.uIcc_of_le har]; exact hs)).mul
                (continuousOn_slice_snd (hcont_Uθ_θ ha.le har hr2) (by rw [Set.uIcc_of_le har]; exact hs))))
        exact hc.intervalIntegrable
      have hzero : ∫ θ in (-Real.pi)..Real.pi, (Uθ s θ ^ 2 + U s θ * Uθ_θ s θ) = 0 := by
        have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
            HasDerivAt (fun φ => U s φ * Uθ s φ) (Uθ s θ ^ 2 + U s θ * Uθ_θ s θ) θ := by
          intro θ _
          have h := (hU_θ s θ hs0.le hs2).mul (hUθ_θ s θ hs0.le hs2)
          have hv : Uθ s θ * Uθ s θ + U s θ * Uθ_θ s θ = Uθ s θ ^ 2 + U s θ * Uθ_θ s θ := by ring
          rwa [hv] at h
        have hc : ContinuousOn (fun θ => Uθ s θ ^ 2 + U s θ * Uθ_θ s θ) (Set.uIcc (-Real.pi) Real.pi) :=
          ((continuousOn_slice_snd (hcont_Uθ ha.le har hr2) (by rw [Set.uIcc_of_le har]; exact hs)).pow 2).add
            ((continuousOn_slice_snd (hcont_U ha.le har hr2) (by rw [Set.uIcc_of_le har]; exact hs)).mul
              (continuousOn_slice_snd (hcont_Uθ_θ ha.le har hr2) (by rw [Set.uIcc_of_le har]; exact hs)))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
        simp [U, Uθ, γ, Real.cos_neg, Real.sin_neg, Real.sin_pi]
      dsimp [H]
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hzero, mul_zero, sub_zero]
    have hRHS_eq : (∫ θ in (-Real.pi)..Real.pi, ∫ s in a..r, H s θ) =
        (∫ θ in (-Real.pi)..Real.pi, r * U r θ * Ur r θ) -
        (∫ θ in (-Real.pi)..Real.pi, a * U a θ * Ur a θ) := by
      have hin : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
          (∫ s in a..r, H s θ) = r * U r θ * Ur r θ - a * U a θ * Ur a θ := by
        intro θ hθ
        have hc := continuousOn_slice_fst hH_cont hθ
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => by rw [Set.uIcc_of_le har] at hs; exact hH_r s θ hs.1 hs.2)
          hc.intervalIntegrable
      rw [intervalIntegral.integral_congr hin]
      have i1 : IntervalIntegrable (fun θ => r * U r θ * Ur r θ) volume (-Real.pi) Real.pi :=
        ((continuousOn_const.mul (continuousOn_slice_snd (hcont_U ha.le har hr2)
          (by rw [Set.uIcc_of_le har]; exact ⟨har, le_rfl⟩))).mul
          (continuousOn_slice_snd (hcont_Ur ha.le har hr2)
            (by rw [Set.uIcc_of_le har]; exact ⟨har, le_rfl⟩))).intervalIntegrable
      have i2 : IntervalIntegrable (fun θ => a * U a θ * Ur a θ) volume (-Real.pi) Real.pi :=
        ((continuousOn_const.mul (continuousOn_slice_snd (hcont_U ha.le har hr2)
          (by rw [Set.uIcc_of_le har]; exact ⟨le_rfl, har⟩))).mul
          (continuousOn_slice_snd (hcont_Ur ha.le har hr2)
            (by rw [Set.uIcc_of_le har]; exact ⟨le_rfl, har⟩))).intervalIntegrable
      exact intervalIntegral.integral_sub i1 i2
    linarith
  have hgrad_outer_cont : ContinuousOn
      (fun s : ℝ => s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ)) (Set.Icc 0 R2) := by
    have hgrad_c : ContinuousOn (fun q : ℝ × ℝ => gradSq u (γ q.1 q.2))
        (Set.Icc 0 R2 ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      have hm := hmaps_rect 0 R2 le_rfl hR2_pos.le le_rfl
      rw [Set.uIcc_of_le hR2_pos.le, Set.uIcc_of_le (by linarith [Real.pi_pos])] at hm
      exact ((hux.continuousOn.comp hγ_cont.continuousOn hm).pow 2).add
        ((huy.continuousOn.comp hγ_cont.continuousOn hm).pow 2)
    exact continuousOn_id.mul
      (continuousOn_intervalIntegral_of_continuousOn hR2_pos.le (by linarith [Real.pi_pos]) hgrad_c)
  have hgreen : ∀ r : ℝ, 0 < r → r ≤ R2 →
      E r = ∫ θ in (-Real.pi)..Real.pi, r * U r θ * Ur r θ := by
    intro r hr0 hr2
    have hbd_cont : ContinuousOn (fun a : ℝ => ∫ θ in (-Real.pi)..Real.pi, a * U a θ * Ur a θ) (Set.Icc 0 R2) := by
      have hU_c := hcont_U le_rfl hR2_pos.le le_rfl
      have hUr_c := hcont_Ur le_rfl hR2_pos.le le_rfl
      rw [Set.uIcc_of_le hR2_pos.le, Set.uIcc_of_le (by linarith [Real.pi_pos])] at hU_c hUr_c
      exact continuousOn_intervalIntegral_of_continuousOn hR2_pos.le (by linarith [Real.pi_pos])
        ((continuousOn_fst.mul hU_c).mul hUr_c)
    have hE_cont : ContinuousOn E (Set.Icc 0 R2) := by
      have h_prim := intervalIntegral.continuousOn_primitive_interval'
        (f := fun s => s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ)) (μ := volume) (a := 0) (b₁ := 0) (b₂ := R2)
        ((hgrad_outer_cont.mono (by rw [Set.uIcc_of_le hR2_pos.le])).intervalIntegrable) Set.left_mem_uIcc
      rw [Set.uIcc_of_le hR2_pos.le] at h_prim
      exact h_prim
    -- Pass to the limit `a = r / (n + 2) → 0⁺`.
    have heq_n : ∀ n : ℕ, E r - E (r / ((n : ℝ) + 2)) =
        (∫ θ in (-Real.pi)..Real.pi, r * U r θ * Ur r θ) -
        (∫ θ in (-Real.pi)..Real.pi, (r / ((n : ℝ) + 2)) * U (r / ((n : ℝ) + 2)) θ * Ur (r / ((n : ℝ) + 2)) θ) := by
      intro n
      set a : ℝ := r / ((n : ℝ) + 2)
      have ha_pos : 0 < a := div_pos hr0 (by positivity)
      have ha_le : a ≤ r := by
        dsimp [a]; rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have h1 : IntervalIntegrable (fun s => s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ)) volume 0 a :=
        (hgrad_outer_cont.mono (by rw [Set.uIcc_of_le ha_pos.le]; exact fun s hs => ⟨hs.1, le_trans hs.2 (le_trans ha_le hr2)⟩)).intervalIntegrable
      have h2 : IntervalIntegrable (fun s => s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ)) volume a r :=
        (hgrad_outer_cont.mono (by rw [Set.uIcc_of_le ha_le]; exact fun s hs => ⟨le_trans ha_pos.le hs.1, le_trans hs.2 hr2⟩)).intervalIntegrable
      have hsp := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hgd := hgreen_diff a r ha_pos ha_le hr2
      dsimp [E]
      linarith
    have hseq : Tendsto (fun n : ℕ => r / ((n : ℝ) + 2)) atTop (𝓝[Set.Icc 0 R2] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), Eventually.of_forall (fun n => ?_)⟩
      have hpos : 0 < r / ((n : ℝ) + 2) := div_pos hr0 (by positivity)
      have hle : r / ((n : ℝ) + 2) ≤ r := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      exact ⟨hpos.le, le_trans hle hr2⟩
    have hL : Tendsto (fun n : ℕ => E r - E (r / ((n : ℝ) + 2))) atTop (𝓝 (E r)) := by
      have h1 : Tendsto (fun n : ℕ => E (r / ((n : ℝ) + 2))) atTop (𝓝 (E 0)) :=
        (hE_cont 0 ⟨le_rfl, hR2_pos.le⟩).tendsto.comp hseq
      have hE0 : E 0 = 0 := by simp [E]
      rw [hE0] at h1
      simpa using tendsto_const_nhds.sub h1
    have hR : Tendsto (fun n : ℕ =>
        (∫ θ in (-Real.pi)..Real.pi, r * U r θ * Ur r θ) -
        (∫ θ in (-Real.pi)..Real.pi, (r / ((n : ℝ) + 2)) * U (r / ((n : ℝ) + 2)) θ * Ur (r / ((n : ℝ) + 2)) θ))
        atTop (𝓝 (∫ θ in (-Real.pi)..Real.pi, r * U r θ * Ur r θ)) := by
      have h1 : Tendsto (fun n : ℕ =>
          ∫ θ in (-Real.pi)..Real.pi, (r / ((n : ℝ) + 2)) * U (r / ((n : ℝ) + 2)) θ * Ur (r / ((n : ℝ) + 2)) θ)
          atTop (𝓝 (∫ θ in (-Real.pi)..Real.pi, 0 * U 0 θ * Ur 0 θ)) :=
        (hbd_cont 0 ⟨le_rfl, hR2_pos.le⟩).tendsto.comp hseq
      simp only [zero_mul, intervalIntegral.integral_zero] at h1
      simpa using tendsto_const_nhds.sub h1
    exact tendsto_nhds_unique hL (hR.congr (fun n => (heq_n n).symm))
  -- Step 3: `F r2 - F r1 = ∫ s in r1..r2, 2 * E s / s` for `0 < r1 ≤ r2 ≤ R2`.
  have hF_diff : ∀ r1 r2 : ℝ, 0 < r1 → r1 ≤ r2 → r2 ≤ R2 →
      F r2 - F r1 = ∫ s in r1..r2, 2 * E s / s := by
    intro r1 r2 hr1_pos hr12 hr2_le
    let J : ℝ → ℝ → ℝ := fun s θ => 2 * U s θ * Ur s θ
    have hJ_cont : ContinuousOn (fun q : ℝ × ℝ => J q.1 q.2)
        (Set.uIcc r1 r2 ×ˢ Set.uIcc (-Real.pi) Real.pi) :=
      (continuousOn_const.mul (hcont_U hr1_pos.le hr12 hr2_le)).mul (hcont_Ur hr1_pos.le hr12 hr2_le)
    have hswap := intervalIntegral_swap_of_continuousOn hr12 (by linarith [Real.pi_pos]) hJ_cont
    have hLHS_eq : (∫ s in r1..r2, ∫ θ in (-Real.pi)..Real.pi, J s θ) = ∫ s in r1..r2, 2 * E s / s := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le hr12] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hr1_pos hs.1
      have hs_le : s ≤ R2 := le_trans hs.2 hr2_le
      have hrew : ∀ θ : ℝ, J s θ = (2 / s) * (s * U s θ * Ur s θ) := fun θ => by
        dsimp [J]; field_simp [hs_pos.ne']
      simp_rw [hrew, intervalIntegral.integral_const_mul]
      rw [← hgreen s hs_pos hs_le]
      ring
    have hRHS_eq : (∫ θ in (-Real.pi)..Real.pi, ∫ s in r1..r2, J s θ) = F r2 - F r1 := by
      have hin : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, (∫ s in r1..r2, J s θ) = U r2 θ ^ 2 - U r1 θ ^ 2 := by
        intro θ hθ
        have hc := continuousOn_slice_fst hJ_cont hθ
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (U s θ) ^ 2) (fun s hs => ?_) hc.intervalIntegrable
        rw [Set.uIcc_of_le hr12] at hs
        have h := (hasDerivAt_pow 2 (U s θ)).comp s (hU_r s θ (le_trans hr1_pos.le hs.1) (le_trans hs.2 hr2_le))
        have hv : ((2 : ℕ) * (U s θ) ^ (2 - 1)) * Ur s θ = J s θ := by dsimp [J]; norm_num
        rwa [hv] at h
      rw [intervalIntegral.integral_congr hin]
      have i1 : IntervalIntegrable (fun θ => (U r2 θ) ^ 2) volume (-Real.pi) Real.pi :=
        ((continuousOn_slice_snd (hcont_U hr1_pos.le hr12 hr2_le)
          (by rw [Set.uIcc_of_le hr12]; exact ⟨hr12, le_rfl⟩)).pow 2).intervalIntegrable
      have i2 : IntervalIntegrable (fun θ => (U r1 θ) ^ 2) volume (-Real.pi) Real.pi :=
        ((continuousOn_slice_snd (hcont_U hr1_pos.le hr12 hr2_le)
          (by rw [Set.uIcc_of_le hr12]; exact ⟨le_rfl, hr12⟩)).pow 2).intervalIntegrable
      exact intervalIntegral.integral_sub i1 i2
    linarith
  -- Step 4: Plain `HasDerivAt` for `E` and `F` on `(0, R2)` (which contains `[R', R1]`).
  have hE_deriv : ∀ r ∈ Set.Icc R' R1,
      HasDerivAt E (2 * r * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hR'_pos hr.1
    have hr2 : r < R2 := lt_of_le_of_lt hr.2 hR12
    rw [← hgrad_int_eq r hr0 hr2.le]
    have hopen : Set.Ioo (0 : ℝ) R2 ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨hr0, hr2⟩
    have hc_at : ContinuousAt (fun s => s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ)) r :=
      (hgrad_outer_cont.mono Set.Ioo_subset_Icc_self).continuousAt hopen
    have hsm : StronglyMeasurableAtFilter (fun s => s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ))
        (𝓝 r) volume :=
      (hgrad_outer_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr0, hr2⟩
    have hint_r : IntervalIntegrable (fun s => s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ)) volume 0 r :=
      (hgrad_outer_cont.mono (by rw [Set.uIcc_of_le hr0.le]; exact fun s hs => ⟨hs.1, le_trans hs.2 hr2.le⟩)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint_r hsm hc_at
  have hE_cont_Icc : ContinuousOn E (Set.Icc 0 R2) := by
    have h_prim := intervalIntegral.continuousOn_primitive_interval'
      (f := fun s => s * ∫ θ in (-Real.pi)..Real.pi, gradSq u (γ s θ)) (μ := volume) (a := 0) (b₁ := 0) (b₂ := R2)
      ((hgrad_outer_cont.mono (by rw [Set.uIcc_of_le hR2_pos.le])).intervalIntegrable) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hR2_pos.le] at h_prim
  have hF_deriv : ∀ r ∈ Set.Icc R' R1, HasDerivAt F (2 * E r / r) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hR'_pos hr.1
    have hr2 : r < R2 := lt_of_le_of_lt hr.2 hR12
    let r0 : ℝ := R' / 2
    have hr0_pos : 0 < r0 := by dsimp [r0]; linarith
    have hopen : Set.Ioo r0 R2 ∈ 𝓝 r := isOpen_Ioo.mem_nhds ⟨by dsimp [r0]; linarith [hr.1], hr2⟩
    have hEq_F : F =ᶠ[𝓝 r] fun t => F r0 + ∫ s in r0..t, 2 * E s / s := by
      filter_upwards [hopen] with t ht
      have := hF_diff r0 t hr0_pos ht.1.le ht.2.le
      linarith
    have hg_cont : ContinuousOn (fun s => 2 * E s / s) (Set.Icc r0 R2) :=
      (continuousOn_const.mul (hE_cont_Icc.mono (fun s hs => ⟨le_trans hr0_pos.le hs.1, hs.2⟩))).div
        continuousOn_id (fun s hs => (lt_of_lt_of_le hr0_pos hs.1).ne')
    have hc_at : ContinuousAt (fun s => 2 * E s / s) r :=
      (hg_cont.mono Set.Ioo_subset_Icc_self).continuousAt hopen
    have hsm : StronglyMeasurableAtFilter (fun s => 2 * E s / s) (𝓝 r) volume :=
      (hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r ⟨by dsimp [r0]; linarith [hr.1], hr2⟩
    have hint_r : IntervalIntegrable (fun s => 2 * E s / s) volume r0 r :=
      (hg_cont.mono (by
        rw [Set.uIcc_of_le (by dsimp [r0]; linarith [hr.1])]
        exact fun s hs => ⟨hs.1, le_trans hs.2 hr2.le⟩)).intervalIntegrable
    have hd := (intervalIntegral.integral_hasDerivAt_right hint_r hsm hc_at).const_add (F r0)
    exact hd.congr_of_eventuallyEq hEq_F
  -- Step 5: Almgren monotonicity + Gronwall + elementary power inequality!
  have hE_nonneg : ∀ r : ℝ, 0 ≤ r → r ≤ R2 → 0 ≤ E r := fun r hr0 hr2 =>
    intervalIntegral.integral_nonneg hr0 (fun s hs => mul_nonneg hs.1
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => by unfold gradSq; positivity)))
  have hF_nonneg : ∀ r : ℝ, 0 ≤ F r := fun r =>
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => sq_nonneg _)
  -- Rewrite LHS and RHS via polar integral formulas.
  have hLHS_polar : ∫ p in ball2 R', gradSq u p = E R' :=
    setIntegral_ball2_eq hR'_pos (lt_trans hR'1 hR1)
      ((hux.continuousOn.pow 2).add (huy.continuousOn.pow 2))
  have hRHS_polar : ∫ p in ball2 R1 \ ball2 R', (u p) ^ 2 = ∫ r in R'..R1, r * F r :=
    setIntegral_annulus_eq hR'_pos hR'1 hR1 (hu.continuousOn.pow 2)
  rw [hLHS_polar, hRHS_polar]
  -- Handle `F R' = 0` or `E R' = 0` first!
  have hFR'_nn : 0 ≤ F R' := hF_nonneg R'
  rcases eq_or_lt_of_le hFR'_nn with hF0 | hF_pos
  · -- If `F R' = 0`, Cauchy–Schwarz gives `E R' = 0`.
    have hU_c : Continuous (fun θ => U R' θ) :=
      hu.continuousOn.comp_continuous ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin)) (fun θ => polar_mem_ball2 hR'_pos.le (lt_trans hR'1 hR1) θ)
    have hUr_c : Continuous (fun θ => R' * Ur R' θ) :=
      continuous_const.mul
        ((Real.continuous_cos.mul (hux.continuousOn.comp_continuous ((continuous_const.mul Real.continuous_cos).prodMk
          (continuous_const.mul Real.continuous_sin)) (fun θ => polar_mem_ball2 hR'_pos.le (lt_trans hR'1 hR1) θ))).add
         (Real.continuous_sin.mul (huy.continuousOn.comp_continuous ((continuous_const.mul Real.continuous_cos).prodMk
          (continuous_const.mul Real.continuous_sin)) (fun θ => polar_mem_ball2 hR'_pos.le (lt_trans hR'1 hR1) θ))))
    have hcs := cauchy_schwarz_interval hU_c hUr_c (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
    have hE_rew : E R' = ∫ θ in (-Real.pi)..Real.pi, U R' θ * (R' * Ur R' θ) := by
      rw [hgreen R' hR'_pos (le_trans hR'1.le hR12.le)]
      refine intervalIntegral.integral_congr (fun θ _ => by ring)
    rw [← hE_rew] at hcs
    have hE0 : E R' = 0 := by
      have : (E R') ^ 2 ≤ 0 := by rw [show (∫ θ in (-Real.pi)..Real.pi, (U R' θ) ^ 2) = F R' from rfl, ← hF0, zero_mul] at hcs; exact hcs
      nlinarith [sq_nonneg (E R')]
    rw [hE0]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hR'1.le (fun r hr =>
      mul_nonneg (le_trans hR'_pos.le hr.1) (hF_nonneg r)))
  · -- Now `0 < F R'`. Since `F' ≥ 0` on `[R', R1]`, `F r ≥ F R' > 0` for all `r ∈ [R', R1]`.
    have hF_mono : MonotoneOn F (Set.Icc R' R1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc R' R1)
        (fun r hr => (hF_deriv r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hF_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          have hr' : r ∈ Set.Icc R' R1 := interior_subset hr
          rw [(hF_deriv r hr').deriv]
          exact div_nonneg (mul_nonneg zero_le_two (hE_nonneg r (le_trans hR'_pos.le hr'.1) (le_trans hr'.2 hR12.le)))
            (le_trans hR'_pos.le hr'.1))
    have hF_pos_on : ∀ r ∈ Set.Icc R' R1, 0 < F r := fun r hr =>
      lt_of_lt_of_le hF_pos (hF_mono ⟨le_rfl, hR'1.le⟩ hr hr.1)
    -- Almgren frequency `N(r) = E(r) / F(r)` is monotone nondecreasing on `[R', R1]`.
    let N : ℝ → ℝ := fun r => E r / F r
    have hN_deriv : ∀ r ∈ Set.Icc R' R1,
        HasDerivAt N (((2 * r * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2) * F r -
          E r * (2 * E r / r)) / (F r) ^ 2) r := fun r hr =>
      (hE_deriv r hr).div (hF_deriv r hr) (hF_pos_on r hr).ne'
    have hN_mono : MonotoneOn N (Set.Icc R' R1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc R' R1)
        (fun r hr => (hN_deriv r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hN_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          have hr' : r ∈ Set.Icc R' R1 := interior_subset hr
          have hr0 : 0 < r := lt_of_lt_of_le hR'_pos hr'.1
          have hr2 : r ≤ R2 := le_trans hr'.2 hR12.le
          rw [(hN_deriv r hr').deriv]
          refine div_nonneg ?_ (sq_nonneg _)
          have hU_c : Continuous (fun θ => U r θ) :=
            hu.continuousOn.comp_continuous ((continuous_const.mul Real.continuous_cos).prodMk
              (continuous_const.mul Real.continuous_sin)) (fun θ => polar_mem_ball2 hr0.le (lt_of_le_of_lt hr2 hR2) θ)
          have hUr_c : Continuous (fun θ => r * Ur r θ) :=
            continuous_const.mul
              ((Real.continuous_cos.mul (hux.continuousOn.comp_continuous ((continuous_const.mul Real.continuous_cos).prodMk
                (continuous_const.mul Real.continuous_sin)) (fun θ => polar_mem_ball2 hr0.le (lt_of_le_of_lt hr2 hR2) θ))).add
               (Real.continuous_sin.mul (huy.continuousOn.comp_continuous ((continuous_const.mul Real.continuous_cos).prodMk
                (continuous_const.mul Real.continuous_sin)) (fun θ => polar_mem_ball2 hr0.le (lt_of_le_of_lt hr2 hR2) θ))))
          have hcs := cauchy_schwarz_interval hU_c hUr_c (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)
          have hE_rew : E r = ∫ θ in (-Real.pi)..Real.pi, U r θ * (r * Ur r θ) := by
            rw [hgreen r hr0 hr2]
            refine intervalIntegral.integral_congr (fun θ _ => by ring)
          have hsq_rew : ∫ θ in (-Real.pi)..Real.pi, (r * Ur r θ) ^ 2 =
              r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2 := by
            simp_rw [mul_pow, intervalIntegral.integral_const_mul]
          rw [← hE_rew, hsq_rew] at hcs
          have hcs' : (E r) ^ 2 ≤ F r * (r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2) := hcs
          have hmul : 0 ≤ (2 / r) * (F r * (r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2) - (E r) ^ 2) :=
            mul_nonneg (by positivity) (by linarith)
          have hident : (2 * r * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2) * F r - E r * (2 * E r / r) =
              (2 / r) * (F r * (r ^ 2 * ∫ θ in (-Real.pi)..Real.pi, (Ur r θ) ^ 2) - (E r) ^ 2) := by
            field_simp [hr0.ne']
          rw [hident]
          exact hmul)
    set ν : ℝ := N R'
    have hν_nn : 0 ≤ ν := div_nonneg (hE_nonneg R' hR'_pos.le (le_trans hR'1.le hR12.le)) hF_pos.le
    rcases eq_or_lt_of_le hν_nn with hν0 | hν_pos
    · have hE0 : E R' = 0 := by
        have h : E R' / F R' = 0 := hν0.symm
        exact (div_eq_zero_iff.mp h).resolve_right hF_pos.ne'
      rw [hE0]
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hR'1.le (fun r hr =>
        mul_nonneg (le_trans hR'_pos.le hr.1) (hF_nonneg r)))
    · -- Gronwall: `G(r) = r ^ (-2ν) * F(r)` is nondecreasing on `[R', R1]`.
      let G : ℝ → ℝ := fun r => r ^ (-(2 * ν)) * F r
      have hG_deriv : ∀ r ∈ Set.Icc R' R1,
          HasDerivAt G (2 * r ^ (-(2 * ν) - 1) * F r * (N r - ν)) r := by
        intro r hr
        have hr0 : 0 < r := lt_of_lt_of_le hR'_pos hr.1
        have hp : HasDerivAt (fun s : ℝ => s ^ (-(2 * ν))) (-(2 * ν) * r ^ (-(2 * ν) - 1)) r :=
          Real.hasDerivAt_rpow_const (Or.inl hr0.ne')
        have hprod := hp.mul (hF_deriv r hr)
        have hFr : F r ≠ 0 := (hF_pos_on r hr).ne'
        have hrpow_eq : r ^ (-(2 * ν)) / r = r ^ (-(2 * ν) - 1) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one r, ← Real.rpow_add hr0]
          ring_nf
        have hv : -(2 * ν) * r ^ (-(2 * ν) - 1) * F r + r ^ (-(2 * ν)) * (2 * E r / r) =
            2 * r ^ (-(2 * ν) - 1) * F r * (N r - ν) := by
          dsimp [N]
          have h1 : r ^ (-(2 * ν)) * (2 * E r / r) = 2 * (r ^ (-(2 * ν)) / r) * E r := by ring
          rw [h1, hrpow_eq]
          field_simp [hFr]
          ring
        rwa [hv] at hprod
      have hG_mono : MonotoneOn G (Set.Icc R' R1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc R' R1)
          (fun r hr => (hG_deriv r hr).continuousAt.continuousWithinAt)
          (fun r hr => (hG_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by
            have hr' : r ∈ Set.Icc R' R1 := interior_subset hr
            have hr0 : 0 < r := lt_of_lt_of_le hR'_pos hr'.1
            rw [(hG_deriv r hr').deriv]
            have hN_ge : ν ≤ N r := hN_mono ⟨le_rfl, hR'1.le⟩ hr' hr'.1
            exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hr0.le _))
              (hF_pos_on r hr').le) (sub_nonneg.mpr hN_ge))
      have hF_lb : ∀ r ∈ Set.Icc R' R1, F R' * (R') ^ (-(2 * ν)) * r ^ (2 * ν + 1) ≤ r * F r := by
        intro r hr
        have hr0 : 0 < r := lt_of_lt_of_le hR'_pos hr.1
        have hle := hG_mono ⟨le_rfl, hR'1.le⟩ hr hr.1
        dsimp [G] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr0.le (2 * ν + 1))
        have hcancel : r ^ (-(2 * ν)) * F r * r ^ (2 * ν + 1) = r * F r := by
          have : r ^ (-(2 * ν)) * r ^ (2 * ν + 1) = r := by
            rw [← Real.rpow_add hr0]; simp
          linear_combination F r * this
        rw [hcancel] at hmul
        linarith
      have hF_cont_Icc : ContinuousOn F (Set.Icc R' R1) :=
        fun r hr => (hF_deriv r hr).continuousAt.continuousWithinAt
      have hint_rF : IntervalIntegrable (fun r => r * F r) volume R' R1 :=
        ((continuousOn_id.mul hF_cont_Icc).mono (by rw [Set.uIcc_of_le hR'1.le])).intervalIntegrable
      have hpow_cont : ContinuousOn (fun r : ℝ => r ^ (2 * ν + 1)) (Set.Icc R' R1) :=
        ContinuousOn.rpow continuousOn_id continuousOn_const
          (fun r hr => Or.inl (lt_of_lt_of_le hR'_pos hr.1).ne')
      have hint_pow : IntervalIntegrable (fun r : ℝ => F R' * (R') ^ (-(2 * ν)) * r ^ (2 * ν + 1)) volume R' R1 :=
        ((continuousOn_const.mul hpow_cont).mono (by rw [Set.uIcc_of_le hR'1.le])).intervalIntegrable
      have hint_mono := intervalIntegral.integral_mono_on hR'1.le hint_pow hint_rF hF_lb
      -- Evaluate `∫ r in R'..R1, r ^ (2 * ν + 1)` by FTC!
      have hpow_int : ∫ r in R'..R1, r ^ (2 * ν + 1) =
          (R1 ^ (2 * ν + 2) - (R') ^ (2 * ν + 2)) / (2 * ν + 2) := by
        have hm0 : 2 * ν + 2 ≠ 0 := by linarith
        have hd : ∀ r ∈ Set.uIcc R' R1,
            HasDerivAt (fun s : ℝ => s ^ (2 * ν + 2) / (2 * ν + 2)) (r ^ (2 * ν + 1)) r := by
          intro r hr
          rw [Set.uIcc_of_le hR'1.le] at hr
          have hr0 : 0 < r := lt_of_lt_of_le hR'_pos hr.1
          have h := (Real.hasDerivAt_rpow_const (p := 2 * ν + 2) (Or.inl hr0.ne')).div_const (2 * ν + 2)
          have hexp : 2 * ν + 2 - 1 = 2 * ν + 1 := by ring
          rw [hexp, mul_div_cancel_left₀ _ hm0] at h
          exact h
        have hc : IntervalIntegrable (fun r : ℝ => r ^ (2 * ν + 1)) volume R' R1 :=
          (hpow_cont.mono (by rw [Set.uIcc_of_le hR'1.le])).intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc, sub_div]
      rw [intervalIntegral.integral_const_mul, hpow_int] at hint_mono
      -- Apply `rpow_sub_one_ge_sq` with `m = 2 * ν + 2 > 2` and `x = (R1 - R') / R' > 0`.
      set m : ℝ := 2 * ν + 2
      set x : ℝ := (R1 - R') / R'
      have hm_gt : 2 < m := by dsimp [m]; linarith
      have hx_pos : 0 < x := div_pos (sub_pos.mpr hR'1) hR'_pos
      have h1x : 1 + x = R1 / R' := by dsimp [x]; field_simp [hR'_pos.ne']; ring
      have hpow_ge := rpow_sub_one_ge_sq hm_gt hx_pos
      rw [h1x, Real.div_rpow (lt_trans hR'_pos hR'1).le hR'_pos.le] at hpow_ge
      have hR'_m_pos : 0 < (R') ^ m := Real.rpow_pos_of_pos hR'_pos m
      have hdiff_ge : m * (2 * ν) * (R1 - R') ^ 2 * (R') ^ (2 * ν) ≤ R1 ^ m - (R') ^ m := by
        have h1 := mul_le_mul_of_nonneg_right hpow_ge hR'_m_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hR'_m_pos.ne', one_mul] at h1
        have h2 : m * (m - 2) * x ^ 2 * (R') ^ m = m * (2 * ν) * (R1 - R') ^ 2 * (R') ^ (2 * ν) := by
          have hrm : (R') ^ m = (R') ^ (2 * ν) * (R') ^ (2 : ℝ) := by
            dsimp [m]; rw [← Real.rpow_add hR'_pos]
          rw [hrm, Real.rpow_two]
          dsimp [m, x]
          field_simp [hR'_pos.ne']
          ring
        linarith
      -- Combine with `hint_mono`!
      have hdiv_ge : 2 * (R1 - R') ^ 2 * E R' ≤
          F R' * (R') ^ (-(2 * ν)) * ((R1 ^ m - (R') ^ m) / m) := by
        have hER'_eq : E R' = ν * F R' := by dsimp [ν, N]; exact (div_mul_cancel₀ _ hF_pos.ne').symm
        have h1 : (2 * ν) * (R1 - R') ^ 2 * (R') ^ (2 * ν) ≤ (R1 ^ m - (R') ^ m) / m := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hF_pos.le (Real.rpow_nonneg hR'_pos.le (-(2 * ν))))
        have h3 : F R' * (R') ^ (-(2 * ν)) * ((2 * ν) * (R1 - R') ^ 2 * (R') ^ (2 * ν)) =
            2 * (R1 - R') ^ 2 * E R' := by
          have hcanc : (R') ^ (-(2 * ν)) * (R') ^ (2 * ν) = 1 := by
            rw [← Real.rpow_add hR'_pos]; simp
          rw [hER'_eq]
          linear_combination (2 * ν * (R1 - R') ^ 2 * F R') * hcanc
        linarith
      have htot : 2 * (R1 - R') ^ 2 * E R' ≤ ∫ r in R'..R1, r * F r := le_trans hdiv_ge hint_mono
      have hdenom_pos : 0 < 2 * (R1 - R') ^ 2 := by positivity
      have hfinal : E R' ≤ (∫ r in R'..R1, r * F r) / (2 * (R1 - R') ^ 2) :=
        (le_div_iff₀ hdenom_pos).mpr (by linarith)
      have hrew : (∫ r in R'..R1, r * F r) / (2 * (R1 - R') ^ 2) =
          1 / 2 / (R1 - R') ^ 2 * ∫ r in R'..R1, r * F r := by
        have hne : R1 - R' ≠ 0 := (sub_pos.mpr hR'1).ne'
        field_simp [hne]
      rwa [hrew] at hfinal

private lemma proof_main :
    ∃ C : ℝ, 0 < C ∧ C < 1 ∧
      ∀ (R R' : ℝ), 0 < R' → R' < R →
      ∀ (u : ℝ × ℝ → ℝ),
        ContDiffOn ℝ ∞ u (ball2 R) →
        (∀ p ∈ ball2 R, laplacian u p = 0) →
        IntegrableOn (fun p => (u p) ^ 2) (ball2 R \ ball2 R') →
        ∫ p in ball2 R', gradSq u p ≤
          (C / (R - R') ^ 2) * ∫ p in ball2 R \ ball2 R', (u p) ^ 2 := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro R R' hR'_pos hR'R u hu hharm hint
  -- Apply `caccioppoli_half_sub` for `R_n = R - (R - R') / (n + 2)` and let `n → ∞`.
  have hbound : ∀ n : ℕ, ∫ p in ball2 R', gradSq u p ≤
      (1 / 2 / ((R - (R - R') / ((n : ℝ) + 2)) - R') ^ 2) *
        ∫ p in ball2 R \ ball2 R', (u p) ^ 2 := by
    intro n
    set R1 : ℝ := R - (R - R') / ((n : ℝ) + 2)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR'1 : R' < R1 := by
      dsimp [R1]
      have : (R - R') / ((n : ℝ) + 2) < R - R' := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    have hR1 : R1 < R := by
      dsimp [R1]
      have : 0 < (R - R') / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
      linarith
    have hstep := caccioppoli_half_sub hR'_pos hR'1 hR1 hu hharm
    have hsub : ball2 R1 \ ball2 R' ⊆ ball2 R \ ball2 R' := by
      intro p hp
      refine ⟨?_, hp.2⟩
      show p.1 ^ 2 + p.2 ^ 2 < R ^ 2
      have h1 : p.1 ^ 2 + p.2 ^ 2 < R1 ^ 2 := hp.1
      have h2 : R1 ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hR1
      linarith
    have hmono : ∫ p in ball2 R1 \ ball2 R', (u p) ^ 2 ≤ ∫ p in ball2 R \ ball2 R', (u p) ^ 2 :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hsub.eventuallyLE
    exact hstep.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  have htend : Tendsto (fun n : ℕ =>
      (1 / 2 / ((R - (R - R') / ((n : ℝ) + 2)) - R') ^ 2) * ∫ p in ball2 R \ ball2 R', (u p) ^ 2)
      atTop (𝓝 ((1 / 2 / (R - R') ^ 2) * ∫ p in ball2 R \ ball2 R', (u p) ^ 2)) := by
    have h0 : Tendsto (fun n : ℕ => (R - R') / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ => (R - (R - R') / ((n : ℝ) + 2)) - R') atTop (𝓝 (R - R')) := by
      simpa using (tendsto_const_nhds.sub h0).sub tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => ((R - (R - R') / ((n : ℝ) + 2)) - R') ^ 2) atTop (𝓝 ((R - R') ^ 2)) :=
      h1.pow 2
    have h3 : Tendsto (fun n : ℕ => 1 / 2 / ((R - (R - R') / ((n : ℝ) + 2)) - R') ^ 2) atTop
        (𝓝 (1 / 2 / (R - R') ^ 2)) :=
      tendsto_const_nhds.div h2 (sq_pos_of_pos (sub_pos.mpr hR'R)).ne'
    exact h3.mul tendsto_const_nhds
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

end OMA.P_mo_173533

theorem OMA.solution : type_of% @OMA.S_mo_173533.main :=
  OMA.P_mo_173533.proof_main
