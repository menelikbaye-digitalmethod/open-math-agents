import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3
import Mathlib

-- Credit: @LiJiaHua1024

/-! Split the number-field parity conjecture into its two classical halves:
H1 asserts that the Hasse-Weil L-function has finite central order and satisfies
a completed functional equation `Γ(2 - s) L(2 - s) = w · Γ(s) L(s)` with root
number `w ∈ {1, -1}` and a completion factor `Γ` analytic and nonvanishing at 1.
H2 is the global root-number parity conjecture identifying `w` with `(-1)^rank`. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2

open Filter Topology

private lemma real_approach_one :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hx)

private lemma reflect_nhdsNE_one :
    Tendsto (fun z : ℂ => 2 - z) (𝓝[≠] 1) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun z : ℂ => 2 - z) 1 := continuousAt_const.«sub» continuousAt_id
    simpa [show (2 : ℂ) - 1 = 1 by ring] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change 2 - z ≠ 1
    intro h
    apply hz
    change z = 1
    linear_combination -h

private lemma root_number_eq_neg_one_zpow {L Γ : ℂ → ℂ} {w : ℤ}
    (hm : MeromorphicAt L 1) (hfin : meromorphicOrderAt L 1 ≠ ⊤)
    (hΓ : AnalyticAt ℂ Γ 1) (hΓ0 : Γ 1 ≠ 0)
    (hfe : ∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)) :
    (-1 : ℂ) ^ ((meromorphicOrderAt L 1).untop₀) = (w : ℂ) := by
  let m := (meromorphicOrderAt L 1).untop₀
  obtain ⟨g, hg, hg0, hfac⟩ := (meromorphicOrderAt_ne_top_iff hm).mp hfin
  have heq : ∀ᶠ z : ℂ in 𝓝[≠] 1,
      (-1 : ℂ) ^ m * (Γ (2 - z) * g (2 - z)) = (w : ℂ) * (Γ z * g z) := by
    filter_upwards [hfe, hfac, reflect_nhdsNE_one.eventually hfac, self_mem_nhdsWithin] with
      z hfe_z hfac_z hfac_ref hz
    have hbase : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    rw [hfac_ref, hfac_z, smul_eq_mul, smul_eq_mul] at hfe_z
    have hpow : (2 - z - 1 : ℂ) ^ m = (-1 : ℂ) ^ m * (z - 1) ^ m := by
      rw [show (2 - z - 1 : ℂ) = (-1 : ℂ) * (z - 1) by ring, mul_zpow]
    rw [hpow] at hfe_z
    have hlin : (z - 1) ^ m * ((-1 : ℂ) ^ m * (Γ (2 - z) * g (2 - z))) =
        (z - 1) ^ m * ((w : ℂ) * (Γ z * g z)) := by
      linear_combination hfe_z
    exact mul_left_cancel₀ (zpow_ne_zero m hbase) hlin
  have hreal := real_approach_one.eventually heq
  have hcont_ref : ContinuousAt (fun z : ℂ => 2 - z) 1 := continuousAt_const.«sub» continuousAt_id
  have hΓ_ref : ContinuousAt (fun z : ℂ => Γ (2 - z)) 1 := by
    have h1 : (2 : ℂ) - 1 = 1 := by ring
    exact (h1 ▸ hΓ.continuousAt).comp hcont_ref
  have hg_ref : ContinuousAt (fun z : ℂ => g (2 - z)) 1 := by
    have h1 : (2 : ℂ) - 1 = 1 := by ring
    exact (h1 ▸ hg.continuousAt).comp hcont_ref
  have hlhs_c : ContinuousAt (fun z : ℂ => (-1 : ℂ) ^ m * (Γ (2 - z) * g (2 - z))) 1 :=
    continuousAt_const.mul (hΓ_ref.mul hg_ref)
  have hrhs_c : ContinuousAt (fun z : ℂ => (w : ℂ) * (Γ z * g z)) 1 :=
    continuousAt_const.mul (hΓ.continuousAt.mul hg.continuousAt)
  have hlhs : Tendsto (fun x : ℝ => (-1 : ℂ) ^ m * (Γ (2 - (x : ℂ)) * g (2 - (x : ℂ))))
      (𝓝[>] 1) (𝓝 ((-1 : ℂ) ^ m * (Γ 1 * g 1))) := by
    have h1 : (2 : ℂ) - 1 = 1 := by ring
    simpa [Function.comp_def, h1] using
      (hlhs_c.tendsto.mono_left nhdsWithin_le_nhds).comp real_approach_one
  have hrhs : Tendsto (fun x : ℝ => (w : ℂ) * (Γ (x : ℂ) * g (x : ℂ)))
      (𝓝[>] 1) (𝓝 ((w : ℂ) * (Γ 1 * g 1))) :=
    (hrhs_c.tendsto.mono_left nhdsWithin_le_nhds).comp real_approach_one
  have hlim_eq : (-1 : ℂ) ^ m * (Γ 1 * g 1) = (w : ℂ) * (Γ 1 * g 1) :=
    tendsto_nhds_unique hlhs (hrhs.congr' (hreal.mono fun _ hx => hx.symm))
  exact mul_right_cancel₀ (mul_ne_zero hΓ0 hg0) hlim_eq

private lemma parity_of_neg_one_zpow {m r : ℤ}
    (h : (-1 : ℂ) ^ m = (-1 : ℂ) ^ r) : m % 2 = r % 2 := by
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite] at h
  by_cases hm : Even m <;> by_cases hr : Even r
  · exact (Int.even_iff.«mp» hm).trans (Int.even_iff.«mp» hr).symm
  · simp [hm, hr] at h
    norm_num at h
  · simp [hm, hr] at h
    norm_num at h
  · have hm' : m % 2 ≠ 0 := fun h0 => hm (Int.even_iff.mpr h0)
    have hr' : r % 2 ≠ 0 := fun h0 => hr (Int.even_iff.mpr h0)
    omega

/-- The Hasse-Weil L-function has finite central order and admits a completed
functional equation with a completion factor analytic and nonvanishing at 1. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ ∧
    ∃ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 ∧ Γ 1 ≠ 0 ∧ (w = 1 ∨ w = -1) ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)

/-- Global root-number parity: the root number of any completed functional
equation for a non-identically-zero meromorphic continuation equals `(-1)^rank`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ →
    ∀ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 → Γ 1 ≠ 0 → (w = 1 ∨ w = -1) →
      (∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)) →
      (w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H1 := by
  intro hfe hpar K _ _ _ E _ L hL
  obtain ⟨hfin, Γ, w, hΓ, hΓ0, hw, heq⟩ := hfe K E L hL
  have hw_rank := hpar K E L hL hfin Γ w hΓ hΓ0 hw heq
  have hm_eq := root_number_eq_neg_one_zpow (hL.1 1) hfin hΓ hΓ0 heq
  exact ⟨(meromorphicOrderAt L 1).untop₀, (WithTop.coe_untop₀_of_ne_top hfin).symm,
    parity_of_neg_one_zpow (hm_eq.trans hw_rank)⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2
