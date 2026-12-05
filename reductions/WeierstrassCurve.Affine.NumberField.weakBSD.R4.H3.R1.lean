import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

/-! Two cofinal dyadic ratio estimates give the one-unit rank window.
The sampled ratio was suggested in notes #675880 and #675955. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1

open Filter WeierstrassCurve
open scoped Topology

/-- Lower bound on a cofinal subsequence; this also excludes a locally zero germ. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    let z := fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (1 / 3 : ℝ) ≤ (2 : ℝ) ^ Module.finrank ℤ E.Point *
      (‖L (z (n + 1))‖ / ‖L (z n)‖)

/-- Upper bound on a possibly different cofinal subsequence. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    let z := fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n
    ∃ᶠ n in atTop, (2 : ℝ) ^ Module.finrank ℤ E.Point *
      (‖L (z (n + 1))‖ / ‖L (z n)‖) ≤ 3

lemma sample_limit : Tendsto (fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n) atTop (𝓝[≠] (1 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n => by simp)⟩
  have h : Tendsto (fun n : ℕ => (2 : ℂ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add h

lemma ratio_limit {L : ℂ → ℂ} {m : ℤ} (hL : MeromorphicAt L 1)
    (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) (r : ℕ) :
    let z := fun n : ℕ => 1 + (2 : ℂ)⁻¹ ^ n
    Tendsto (fun n => (2 : ℝ)^r * (‖L (z (n + 1))‖ / ‖L (z n)‖)) atTop
      (𝓝 ((2 : ℝ)^((r : ℤ) - m))) := by
  obtain ⟨g, hg, hg1, he⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  intro z
  have hzg : Tendsto (fun n => ‖g (z n)‖) atTop (𝓝 ‖g 1‖) :=
    (hg.continuousAt.tendsto.comp (sample_limit.mono_right nhdsWithin_le_nhds)).norm
  have hzg' : Tendsto (fun n => ‖g (z (n + 1))‖) atTop (𝓝 ‖g 1‖) :=
    hzg.comp (tendsto_add_atTop_nat 1)
  have hgn : ‖g 1‖ ≠ 0 := norm_ne_zero_iff.mpr hg1
  have hq : Tendsto (fun n => ‖g (z (n + 1))‖ / ‖g (z n)‖) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_self hgn] using hzg'.div hzg hgn
  have ht := hq.const_mul ((2 : ℝ)^((r : ℤ) - m))
  rw [mul_one] at ht
  apply ht.congr'
  have hfac : ∀ᶠ n : ℕ in atTop, L (z n) = (z n - 1)^m * g (z n) :=
    (sample_limit.eventually he).mono fun n hn => by simpa only [smul_eq_mul] using hn
  have hfac' : ∀ᶠ n : ℕ in atTop, L (z (n+1)) = (z (n+1) - 1)^m * g (z (n+1)) :=
    (tendsto_add_atTop_nat 1).eventually hfac
  filter_upwards [hfac, hfac'] with n hn hn'
  have hs : z (n+1) - 1 = (2 : ℂ)⁻¹ * (z n - 1) := by
    change 1 + (2 : ℂ)⁻¹ ^ (n+1) - 1 = (2 : ℂ)⁻¹ * (1 + (2 : ℂ)⁻¹ ^ n - 1)
    rw [add_sub_cancel_left, add_sub_cancel_left, pow_succ']
  have hzn : z n - 1 ≠ 0 := by simp [z]
  have hnorm : ‖(z n - 1) ^ m‖ ≠ 0 := norm_ne_zero_iff.mpr (zpow_ne_zero _ hzn)
  have hc : (2 : ℝ)^((r : ℤ) - m) = (2 : ℝ)^r * ‖((2 : ℂ)⁻¹) ^ m‖ := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, norm_zpow, norm_inv,
      Complex.norm_ofNat, inv_zpow]
  simp only [hc, hn, hn', hs, mul_zpow, norm_mul]
  have hcancel : (‖((2 : ℂ)⁻¹)^m‖ * ‖(z n - 1)^m‖ * ‖g (z (n+1))‖) /
      (‖(z n - 1)^m‖ * ‖g (z n)‖) = ‖((2 : ℂ)⁻¹)^m‖ * (‖g (z (n+1))‖ / ‖g (z n)‖) := by
    rw [mul_comm ‖((2 : ℂ)⁻¹)^m‖, mul_assoc, mul_div_mul_left _ _ hnorm, mul_div_assoc]
  rw [hcancel, mul_assoc]

lemma order_window {L : ℂ → ℂ} (hL : MeromorphicAt L 1) (r : ℕ)
    (h₁ : ∃ᶠ n in atTop, (1 / 3 : ℝ) ≤ (2 : ℝ)^r *
      (‖L (1 + (2 : ℂ)⁻¹ ^ (n+1))‖ / ‖L (1 + (2 : ℂ)⁻¹ ^ n)‖))
    (h₂ : ∃ᶠ n in atTop, (2 : ℝ)^r *
      (‖L (1 + (2 : ℂ)⁻¹ ^ (n+1))‖ / ‖L (1 + (2 : ℂ)⁻¹ ^ n)‖) ≤ 3) :
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧ (r : ℤ) - 1 ≤ m ∧ m ≤ (r : ℤ) + 1 := by
  have hfinite : meromorphicOrderAt L 1 ≠ ⊤ := by
    intro htop
    have hzero := sample_limit.eventually (meromorphicOrderAt_eq_top_iff.mp htop)
    obtain ⟨n, hn, hz⟩ := (h₁.and_eventually hzero).exists
    rw [hz, norm_zero, div_zero, mul_zero] at hn
    norm_num at hn
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have ht := ratio_limit hL hm.symm r
  have hlow : (1 / 3 : ℝ) ≤ (2 : ℝ)^((r : ℤ)-m) := by
    by_contra! h
    obtain ⟨n, hle, hlt⟩ := (h₁.and_eventually (ht.eventually_lt tendsto_const_nhds h)).exists
    exact (not_lt_of_ge hle) hlt
  have hhigh : (2 : ℝ)^((r : ℤ)-m) ≤ 3 := by
    by_contra! h
    obtain ⟨n, hle, hlt⟩ := (h₂.and_eventually (tendsto_const_nhds.eventually_lt ht h)).exists
    exact (not_lt_of_ge hle) hlt
  have hl : (-2 : ℤ) < (r : ℤ) - m := (zpow_lt_zpow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mp
    ((by norm_num : (2 : ℝ)^(-2 : ℤ) < 1/3).trans_le hlow)
  have hu : (r : ℤ) - m < 2 := (zpow_lt_zpow_iff_right₀ (by norm_num : 1 < (2 : ℝ))).mp
    (hhigh.trans_lt (by norm_num : (3 : ℝ) < (2 : ℝ)^(2 : ℤ)))
  exact ⟨m, hm.symm, by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H3 := by
  intro h₁ h₂ K _ _ _ E _ L hL
  exact order_window (hL.1 1) _ (h₁ K E L hL) (h₂ K E L hL)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R1
