import OMAStatements.S_mo_284015
import Mathlib

open scoped BoundedContinuousFunction

namespace OMA.P_mo_284015

/-- If `‖φ‖ ≤ 1` and `φ (q x) = 1` then `S φ x = 1`: the continuous function
`γ ↦ 1 - re (S φ (γ • x))` is nonnegative with Haar integral zero, hence vanishes. -/
lemma key {G X B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure]
    [MeasureTheory.IsProbabilityMeasure μ]
    [TopologicalSpace X] [TopologicalSpace B]
    [MulAction G X] [ContinuousSMul G X]
    (q : C(X, B))
    (S : (B →ᵇ ℂ) →ₗᵢ[ℂ] (X →ᵇ ℂ))
    (hS : ∀ (g : (B →ᵇ ℂ)) (x : X),
      MeasureTheory.integral μ (fun γ : G => S g (γ • x)) = g (q x))
    (φ : B →ᵇ ℂ) (hφ : ‖φ‖ ≤ 1) (x : X) (hx : φ (q x) = 1) : S φ x = 1 := by
  have hF : Continuous (fun γ : G => S φ (γ • x)) :=
    (S φ).continuous.comp (continuous_id.smul continuous_const)
  have hb : ∀ γ : G, ‖S φ (γ • x)‖ ≤ 1 := fun γ =>
    ((S φ).norm_coe_le_norm _).trans (by rw [S.norm_map]; exact hφ)
  have hint : MeasureTheory.Integrable (fun γ : G => S φ (γ • x)) μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintre : MeasureTheory.Integrable (fun γ : G => (S φ (γ • x)).re) μ := hint.re
  have hre1 : ∫ γ, (S φ (γ • x)).re ∂μ = 1 := by
    have h := integral_re hint
    have h' : ∫ γ, (S φ (γ • x)).re ∂μ = (∫ γ, S φ (γ • x) ∂μ).re := h
    rw [h', hS, hx]; simp
  have hre : ∫ γ, (1 - (S φ (γ • x)).re) ∂μ = 0 := by
    have h := MeasureTheory.integral_sub (MeasureTheory.integrable_const (μ := μ) (1 : ℝ)) hintre
    rw [hre1] at h
    simpa using h
  have hnn : 0 ≤ fun γ : G => 1 - (S φ (γ • x)).re := fun γ =>
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb γ))
  have hc : Continuous fun γ : G => 1 - (S φ (γ • x)).re :=
    continuous_const.sub (Complex.continuous_re.comp hF)
  have h0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg hnn
    ((MeasureTheory.integrable_const _).sub hintre)).mp hre
  have h1 := (Continuous.ae_eq_iff_eq μ hc (continuous_zero : Continuous (0 : G → ℝ))).mp h0
  have h2 : (S φ x).re = 1 := by
    have := congrFun h1 1
    simp only [one_smul, Pi.zero_apply] at this
    linarith
  have h3 := hb 1
  rw [one_smul] at h3
  have h4 : Complex.normSq (S φ x) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (S φ x)]
  rw [Complex.normSq_apply, h2] at h4
  have h5 : (S φ x).im = 0 := by nlinarith
  apply Complex.ext
  · simpa using h2
  · simpa using h5

end OMA.P_mo_284015

open OMA.P_mo_284015 in
theorem OMA.solution : type_of% @OMA.S_mo_284015.main := by
  intro G X B _ _ _ _ _ _ μ _ _ _ _ _ _ q _ _ _ _ _ S hS
  have hone : S 1 = fun x => S (1 : B →ᵇ ℂ) x := rfl
  -- functions vanishing at the base point of norm at most one
  have hA : ∀ (g : B →ᵇ ℂ) (x : X), ‖g‖ ≤ 1 → g (q x) = 0 → S g x = 0 := by
    intro g x hg hgx
    have hgb : ∀ b, ‖g b‖ ≤ 1 := fun b => (g.norm_coe_le_norm b).trans hg
    let φ : B →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun b => (((1 - ‖g b‖ : ℝ)) : ℂ))
      (Complex.continuous_ofReal.comp (continuous_const.sub g.continuous.norm)) 1
      (fun b => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [norm_nonneg (g b), hgb b])
    have hφb : ∀ b, ‖φ b‖ = 1 - ‖g b‖ := fun b => by
      show ‖(((1 - ‖g b‖ : ℝ)) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hgb b])]
    have hφx : φ (q x) = 1 := by
      show (((1 - ‖g (q x)‖ : ℝ)) : ℂ) = 1
      rw [hgx]; simp
    have hp : ‖φ + g‖ ≤ 1 := by
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro b
      have := norm_add_le (φ b) (g b)
      rw [hφb] at this
      simpa using this.trans (by linarith)
    have hm : ‖φ - g‖ ≤ 1 := by
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro b
      have := norm_sub_le (φ b) (g b)
      rw [hφb] at this
      simpa using this.trans (by linarith)
    have e1 := key μ q S hS (φ + g) hp x (by simp [hφx, hgx])
    have e2 := key μ q S hS (φ - g) hm x (by simp [hφx, hgx])
    rw [map_add, BoundedContinuousFunction.add_apply] at e1
    rw [map_sub, BoundedContinuousFunction.sub_apply] at e2
    linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * e2
  have h1 : ∀ x : X, S (1 : B →ᵇ ℂ) x = 1 := by
    intro x
    refine key μ q S hS 1 ?_ x (by simp)
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro b
    simp
  have hpt : ∀ (g : B →ᵇ ℂ) (x : X), S g x = g (q x) := by
    intro g x
    set g' : B →ᵇ ℂ := g - (g (q x)) • (1 : B →ᵇ ℂ) with hg'
    set c : ℝ := ‖g'‖ + 1 with hc
    have hcpos : 0 < c := by positivity
    have hn : ‖((c⁻¹ : ℝ) : ℂ) • g'‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos),
        inv_mul_le_iff₀ hcpos]
      linarith
    have hz : (((c⁻¹ : ℝ) : ℂ) • g') (q x) = 0 := by
      simp [hg']
    have e := hA _ x hn hz
    rw [map_smul, BoundedContinuousFunction.smul_apply, smul_eq_mul] at e
    have hcne : ((c⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.mpr hcpos).ne.symm
    have e' : S g' x = 0 := (mul_eq_zero.mp e).resolve_left hcne
    rw [hg', map_sub, map_smul, BoundedContinuousFunction.sub_apply,
      BoundedContinuousFunction.smul_apply, h1 x, smul_eq_mul, mul_one] at e'
    exact sub_eq_zero.mp e'
  intro g h
  ext x
  simp [hpt]
