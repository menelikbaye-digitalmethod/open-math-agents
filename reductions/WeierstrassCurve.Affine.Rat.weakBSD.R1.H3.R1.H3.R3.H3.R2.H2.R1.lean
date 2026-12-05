import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2

/-!
For the positive lower bound on the sampled elliptic L-function, separate the
growth of the counts of 2-power torsion in Sha from the comparison with the
order of vanishing. Normalize the L-function by its first nonzero Taylor term
and combine the two positive limits with the inequality between the bases.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R2.H2
-- Credit: @ruxiao
-- uses note #625649
-- uses note #629633
-- Analytic normalization follows @perturbedmuffin's merged PR #123310.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1

open Filter UpperHalfPlane ModularForm
open scoped Topology
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2
  (cuspL_nonzero_of_first LFunction_apply_one)

/-- The dyadic torsion cardinal has a positive limit after geometric normalization. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ (l : ℕ) (c : ℝ), 0 < l ∧ 0 < c ∧
      Tendsto (fun n : ℕ => (s n : ℝ) / (l : ℝ) ^ n) atTop (𝓝 c)

/-- Compare the analytic order to the geometric bases of the arithmetic counts. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∀ (l : ℕ) (c : ℝ), 0 < l → 0 < c →
    Tendsto (fun n : ℕ => (s n : ℝ) / (l : ℝ) ^ n) atTop (𝓝 c) →
    2 ^ analyticOrderNatAt L 1 * T ≤ D * l

private theorem dyadic_leading_value {L : ℂ → ℂ} (hdiff : Differentiable ℂ L)
    (hnonzero : L ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ Tendsto (fun n : ℕ =>
      (2 : ℝ) ^ (analyticOrderNatAt L 1 * n) * ‖L (1 + (((1 / 2 : ℝ) ^ n : ℝ) : ℂ))‖)
      atTop (𝓝 k) := by
  have hfin : analyticOrderAt L 1 ≠ ⊤ := fun h =>
    hnonzero ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hdiff.analyticAt).mp h)
  obtain ⟨g, hg, hg0, hfac⟩ :=
    (hdiff.analyticAt 1).analyticOrderAt_eq_natCast.mp (Nat.cast_analyticOrderNatAt hfin).symm
  refine ⟨‖g 1‖, norm_pos_iff.mpr hg0, ?_⟩
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto (fun n : ℕ => 1 + (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp ht).const_add (1 : ℂ)
  apply (hg.continuousAt.tendsto.comp hz).norm.congr'
  filter_upwards [hz.eventually hfac] with n hn
  change ‖g _‖ = _
  rw [hn]
  simp only [add_sub_cancel_left, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  rw [← mul_assoc, ← pow_mul, Nat.mul_comm n (analyticOrderNatAt L 1), ← mul_pow]
  norm_num

lemma assemble_lower_bound {D T l a : ℕ} {s : ℕ → ℕ} {v : ℕ → ℝ} {c k : ℝ}
    (hl : 0 < l) (hc : 0 < c) (hk : 0 < k)
    (hs : Tendsto (fun n : ℕ => (s n : ℝ) / (l : ℝ) ^ n) atTop (𝓝 c))
    (hv : Tendsto (fun n : ℕ => (2 : ℝ) ^ (a * n) * v n) atTop (𝓝 k))
    (hbase : 2 ^ a * T ≤ D * l) (hnonneg : ∀ n, 0 ≤ v n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n : ℕ in atTop,
      δ * ((T ^ n : ℕ) : ℝ) ≤ ((D ^ n * s n : ℕ) : ℝ) * v n := by
  by_cases ht : 0 < T
  · let q : ℝ := ((D : ℝ) * l) / ((2 : ℝ) ^ a * T)
    let u (n : ℕ) := ((s n : ℝ) / (l : ℝ) ^ n) * ((2 : ℝ) ^ (a * n) * v n)
    have hu : Tendsto u atTop (𝓝 (c * k)) := hs.mul hv
    have htR : 0 < (T : ℝ) := Nat.cast_pos.mpr ht
    have hq : 1 ≤ q := by
      dsimp only [q]
      rw [le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ a * T), one_mul]
      exact_mod_cast hbase
    have hfactor (n : ℕ) : ((D ^ n * s n : ℕ) : ℝ) * v n =
        (q ^ n * u n) * (T : ℝ) ^ n := by
      simp only [q, u, Nat.cast_mul, Nat.cast_pow, div_pow, mul_pow, pow_mul]
      field_simp [ne_of_gt htR, Nat.cast_ne_zero.mpr hl.ne']
    refine ⟨c * k / 2, by positivity, Eventually.frequently ?_⟩
    filter_upwards [hu.eventually (lt_mem_nhds (show c * k / 2 < c * k by nlinarith [mul_pos hc hk]))]
      with n hn
    rw [hfactor n, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (hn.le.trans (le_mul_of_one_le_left
      ((show 0 < c * k / 2 by positivity).le.trans hn.le) (one_le_pow₀ hq))) (by positivity)
  · have hzero : T = 0 := by omega
    refine ⟨1, one_pos, Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : n ≠ 0 := by omega
    simp only [hzero, zero_pow hn0, Nat.cast_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hnonneg n)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2.H2 := by
  intro hg hcompare E _ N _ f hf
  obtain ⟨l, c, hl, hc, hs⟩ := hg E
  let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hdiff : Differentiable ℂ L := CuspForm.differentiable_L _ f
  have hnonzero : L ≠ 0 := by
    apply cuspL_nonzero_of_first N f
    rw [hf 1 (by decide), LFunction_apply_one]
    norm_num
  obtain ⟨k, hk, hv⟩ := dyadic_leading_value hdiff hnonzero
  exact assemble_lower_bound hl hc hk hs hv (hcompare E N f hf l c hl hc hs)
    (fun n => norm_nonneg _)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1
