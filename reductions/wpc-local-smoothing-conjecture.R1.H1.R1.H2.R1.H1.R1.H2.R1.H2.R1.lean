import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
   WavePackets/{AllScales,Homogeneity,Bernstein,NormalizedCritical}. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ContDiff ENNReal
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Normalized small-scale periodic critical estimate (source:
`normalized_periodic_critical_of_packet_solvability`). -/
def H1 : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ φ : Space n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
  let p := ENNReal.ofReal (2*(n:ℝ)/(n-1))
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let periodicW := fun (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * φ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g → eLpNorm g p volume ≤ 1 →
      eLpNorm (fun z : ℝ × UnitAddTorus (Fin n) => periodicW h z.1 g z.2) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        .ofReal (C*(1+Real.log (1/h))^(2*n+5))

/-- Coarse Bernstein bound (source: `periodic_coarse_bernstein`). -/
def H2 : Prop := ∀ (n : ℕ), ∀ φ : Space n → ℂ, Continuous φ → HasCompactSupport φ →
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let periodicW := fun (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * φ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ g : UnitAddTorus (Fin n) → ℂ, ∀ t x,
    ‖periodicW h t g x‖ ≤ C * (h⁻¹) ^ n * ∫ y, ‖g y‖

theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro S B n hn φ hd hc hz
  obtain ⟨Cs, h₀, hCs, hh₀, hh₀1, hsmall⟩ := S n hn φ hd hc hz
  obtain ⟨Cb, hCb, hlarge⟩ := B n φ hd.continuous hc
  intro p freq W TB
  let μ : Measure (ℝ × UnitAddTorus (Fin n)) := (volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume
  have hp1 : (1:ℝ) ≤ 2*(n:ℝ)/(n-1) := by
    have : (1:ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ (by linarith)]; linarith
  have hp : (1 : ℝ≥0∞) ≤ p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hμ : μ Set.univ = 1 := by
    simp only [μ]; rw [← Set.univ_prod_univ, Measure.prod_prod]; norm_num [Real.volume_Icc]
  have hW_ae : ∀ h t (f g : UnitAddTorus (Fin n) → ℂ), f =ᵐ[volume] g → W h t f = W h t g := by
    intro h t f g hfg; funext x; apply tsum_congr; intro k
    have he : UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k := by
      apply integral_congr_ae; filter_upwards [hfg] with y hy; rw [hy]
    simp only [he]
  have hW0 : ∀ h t, W h t (0 : UnitAddTorus (Fin n) → ℂ) = 0 := by
    intro h t; funext x; simp [W, UnitAddTorus.mFourierCoeff]
  have hWs : ∀ h t (c : ℝ) (f : UnitAddTorus (Fin n) → ℂ), W h t (c • f) = c • W h t f := by
    intro h t c f; funext x
    have he (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff (c • f) k = c • UnitAddTorus.mFourierCoeff f k := by
      unfold UnitAddTorus.mFourierCoeff
      simp only [Pi.smul_apply, smul_comm (UnitAddTorus.mFourier (-k) _) c]
      exact integral_smul c _
    simp only [W, he, Pi.smul_apply]
    simp only [mul_smul_comm, smul_mul_assoc, tsum_const_smul'']
  let B' : ℝ := Cb * (h₀⁻¹) ^ n
  have hB : 0 ≤ B' := by dsimp [B']; positivity
  refine ⟨Cs + B', by linarith, ?_⟩
  intro h hh hh1 f hf hfp
  change eLpNorm (fun z : ℝ × UnitAddTorus (Fin n) => W h z.1 f z.2) p μ ≤ _
  let L := (1+Real.log (1/h))^(2*n+5)
  have hL : 1 ≤ L := one_le_pow₀ (by
    have := Real.log_nonneg ((le_div_iff₀ hh).mpr (by simpa using hh1) : 1 ≤ 1/h); linarith)
  have hnorm : ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g → eLpNorm g p volume ≤ 1 →
      eLpNorm (fun z : ℝ × UnitAddTorus (Fin n) => W h z.1 g z.2) p μ ≤ .ofReal ((Cs + B') * L) := by
    intro g hg hgi hgn
    by_cases hhs : h ≤ h₀
    · exact (hsmall h hh hhs g hg hgi hgn).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    · have hL1 : (∫ y, ‖g y‖) ≤ 1 := by
        have h1 : ENNReal.ofReal (∫ y, ‖g y‖) ≤ 1 := by
          rw [ofReal_integral_norm_eq_lintegral_enorm hgi, ← eLpNorm_one_eq_lintegral_enorm]
          exact (eLpNorm_le_eLpNorm_of_exponent_le hp hgi.aestronglyMeasurable).trans hgn
        exact_mod_cast h1
      have hpt (q : ℝ × UnitAddTorus (Fin n)) : ‖W h q.1 g q.2‖ ≤ B' := by
        apply (hlarge h hh hh1 g q.1 q.2).trans
        have hi : (h⁻¹) ^ n ≤ (h₀⁻¹) ^ n :=
          pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ hh hh₀).mpr (le_of_not_ge hhs)) _
        calc Cb * (h⁻¹) ^ n * ∫ y, ‖g y‖ ≤ Cb * (h⁻¹) ^ n * 1 :=
              mul_le_mul_of_nonneg_left hL1 (by positivity)
          _ ≤ B' := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hi hCb.le
      have hout := eLpNorm_le_of_ae_bound (p := p) (μ := μ) (Filter.Eventually.of_forall hpt)
      rw [show μ Set.univ = 1 from hμ, ENNReal.one_rpow, one_mul] at hout
      exact hout.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hB (sub_nonneg.mpr hL)]))
  by_cases hz0 : eLpNorm f p volume = 0
  · have he := (eLpNorm_eq_zero_iff hfp.aestronglyMeasurable hp0).mp hz0
    have ht : (fun z : ℝ × UnitAddTorus (Fin n) => W h z.1 f z.2) = 0 := by
      funext z; rw [hW_ae h z.1 f 0 he, hW0]; rfl
    simp [ht, hz0]
  let c : ℝ := (eLpNorm f p volume).toReal
  have hc : 0 < c := ENNReal.toReal_pos hz0 hfp.eLpNorm_ne_top
  have hcE : ENNReal.ofReal c = eLpNorm f p volume := ENNReal.ofReal_toReal hfp.eLpNorm_ne_top
  let g : UnitAddTorus (Fin n) → ℂ := c⁻¹ • f
  have hgn : eLpNorm g p volume ≤ 1 := by
    rw [show g = c⁻¹ • f from rfl, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hc.le),
      ENNReal.ofReal_inv_of_pos hc, hcE]
    exact (ENNReal.inv_mul_cancel hz0 hfp.eLpNorm_ne_top).le
  have hfg : f = c • g := by simp [g, smul_smul, hc.ne']
  have ho : (fun z : ℝ × UnitAddTorus (Fin n) => W h z.1 f z.2) = c • (fun z : ℝ × UnitAddTorus (Fin n) => W h z.1 g z.2) := by
    funext z; rw [hfg, hWs]; rfl
  rw [ho, eLpNorm_const_smul, Real.enorm_eq_ofReal hc.le, hcE, mul_comm]
  exact mul_le_mul' (hnorm g (hf.const_smul _) ((hfp.integrable hp).smul _) hgn) le_rfl
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
