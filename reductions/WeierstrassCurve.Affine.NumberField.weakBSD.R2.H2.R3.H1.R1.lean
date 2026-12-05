import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3

/-! A nonzero analytic anchor and a two-sided real-axis sign test suffice for
parity of the integer central order. The ratio argument also handles poles
and does not require a prescribed value at the centre. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1

open Filter
open scoped Topology

/-- A nonzero regular point exists in the defining half-plane. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ x : ℝ, 3/2 < x ∧ AnalyticAt ℂ L (x : ℂ) ∧ L (x : ℂ) ≠ 0

/-- The sign across the centre agrees with the rank sign arbitrarily close to the centre. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < (((-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)) *
      (L (1 - (t : ℂ)) / L (1 + (t : ℂ)))).re

lemma reflected_ratio_limit {f : ℂ → ℂ} (hf : MeromorphicAt f 1)
    (hfin : meromorphicOrderAt f 1 ≠ ⊤) :
    Tendsto (fun t : ℝ ↦ f (1 - (t : ℂ)) / f (1 + (t : ℂ))) (𝓝[>] 0)
      (𝓝 ((-1 : ℂ)^((meromorphicOrderAt f 1).untop₀))) := by
  let m := (meromorphicOrderAt f 1).untop₀
  obtain ⟨g, hg, hg0, hfact⟩ := (meromorphicOrderAt_ne_top_iff hf).mp hfin
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have plus : Tendsto (fun t : ℝ ↦ 1 + (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ht.const_add (1 : ℂ)
  have minus : Tendsto (fun t : ℝ ↦ 1 - (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ht (a := (1 : ℂ))
  have hp : Tendsto (fun t : ℝ ↦ 1 + (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨plus, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht₀
    change 1 + (t : ℂ) ≠ 1
    simpa using Complex.ofReal_ne_zero.mpr (show 0 < t from ht₀).ne'
  have hm : Tendsto (fun t : ℝ ↦ 1 - (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨minus, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht₀
    change 1 - (t : ℂ) ≠ 1
    simpa using Complex.ofReal_ne_zero.mpr (show 0 < t from ht₀).ne'
  have hplus := hg.continuousAt.tendsto.comp plus
  have hminus := hg.continuousAt.tendsto.comp minus
  have hlim : Tendsto (fun t : ℝ ↦ (-1 : ℂ)^m * (g (1 - (t : ℂ)) / g (1 + (t : ℂ))))
      (𝓝[>] 0) (𝓝 ((-1 : ℂ)^m)) := by
    simpa [Function.comp_def, hg0] using (hminus.div hplus hg0).const_mul ((-1 : ℂ)^m)
  apply hlim.congr'
  filter_upwards [hm.eventually hfact, hp.eventually hfact, self_mem_nhdsWithin] with t h₁ h₂ ht₀
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < t from ht₀).ne'
  rw [h₁, h₂, show (1 - (t : ℂ)) - 1 = (-1 : ℂ) * (t : ℂ) by ring,
    add_sub_cancel_left, mul_zpow, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [mul_div_assoc, mul_div_mul_left _ _ (zpow_ne_zero m ht')]

private lemma parity_of_frequent_sign {f : ℂ → ℂ} (hf : MeromorphicAt f 1)
    (hfin : meromorphicOrderAt f 1 ≠ ⊤) (r : ℤ)
    (hs : ∃ᶠ t : ℝ in 𝓝[>] 0,
      0 < (((-1 : ℂ)^r) * (f (1 - (t : ℂ)) / f (1 + (t : ℂ)))).re) :
    (meromorphicOrderAt f 1).untop₀ % 2 = r % 2 := by
  let m := (meromorphicOrderAt f 1).untop₀
  have hlim := (Complex.continuous_re.tendsto _).comp ((reflected_ratio_limit hf hfin).const_mul ((-1 : ℂ)^r))
  have hsgn : 0 ≤ (((-1 : ℂ)^r) * ((-1 : ℂ)^m)).re :=
    ge_of_tendsto_of_frequently hlim (hs.mono fun _ h ↦ h.le)
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite] at hsgn
  change m % 2 = r % 2
  by_cases hm : Even m <;> by_cases hr : Even r
  · exact (Int.even_iff.mp hm).trans (Int.even_iff.mp hr).symm
  · norm_num [hm, hr, Complex.mul_re] at hsgn
  · norm_num [hm, hr, Complex.mul_re] at hsgn
  · have hm' : m % 2 ≠ 0 := fun h ↦ hm (Int.even_iff.mpr h)
    have hr' : r % 2 ≠ 0 := fun h ↦ hr (Int.even_iff.mpr h)
    omega

/-- At finite order, the sign test is exact; if parity holds the inequality is eventually strict. -/
theorem frequent_sign_iff_parity {f : ℂ → ℂ} (hf : MeromorphicAt f 1)
    (hfin : meromorphicOrderAt f 1 ≠ ⊤) (r : ℤ) :
    (∃ᶠ t : ℝ in 𝓝[>] 0,
      0 < (((-1 : ℂ)^r) * (f (1 - (t : ℂ)) / f (1 + (t : ℂ)))).re) ↔
    (meromorphicOrderAt f 1).untop₀ % 2 = r % 2 := by
  refine ⟨parity_of_frequent_sign hf hfin r, fun h ↦ ?_⟩
  let m := (meromorphicOrderAt f 1).untop₀
  have hlim := (Complex.continuous_re.tendsto _).comp
    ((reflected_ratio_limit hf hfin).const_mul ((-1 : ℂ)^r))
  have hp : Even m ↔ Even r := by simp only [Int.even_iff, m, h]
  have hpos : 0 < (((-1 : ℂ)^r) * ((-1 : ℂ)^m)).re := by
    rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
    by_cases hr : Even r <;> norm_num [hr, hp, Complex.mul_re]
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < (((-1 : ℂ)^r) * (f (1 - (t : ℂ)) / f (1 + (t : ℂ)))).re :=
    hlim.eventually (lt_mem_nhds hpos)
  exact he.frequently

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H1 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨x, _, hAn, hn⟩ := h1 K E L hL
  have hz : meromorphicOrderAt L (x : ℂ) = 0 := by
    rw [hAn.meromorphicOrderAt_eq, hAn.analyticOrderAt_eq_zero.mpr hn]
    rfl
  have hfin := (hL.1.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨_, by rw [hz]; simp⟩) 1
  exact ⟨(meromorphicOrderAt L 1).untop₀, (WithTop.coe_untop₀_of_ne_top hfin).symm,
    parity_of_frequent_sign (hL.1 1) hfin _ (h2 K E L hL)⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1
