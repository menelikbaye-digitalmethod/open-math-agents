import OMAStatements.S_mo_47025
import Mathlib

open scoped InnerProductSpace
open Set OMA.S_mo_47025

namespace OMA.P_mo_47025

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private theorem objective_gap (B : F →L[ℝ] G) (c : G) (y d : F) (μ : ℝ)
    (hstationary : ⟪B y - c, B d⟫_ℝ + μ * ⟪y, d⟫_ℝ = 0)
    (hlevel : ‖y + d‖ = ‖y‖) :
    ‖B (y + d) - c‖ ^ 2 - ‖B y - c‖ ^ 2 = ‖B d‖ ^ 2 + μ * ‖d‖ ^ 2 := by
  have hinner : 2 * ⟪y, d⟫_ℝ + ‖d‖ ^ 2 = 0 := by
    have h := norm_add_sq_real y d
    rw [hlevel] at h
    linarith
  rw [map_add, show B y + B d - c = B y - c + B d by abel, norm_add_sq_real]
  have h : μ * (2 * ⟪y, d⟫_ℝ + ‖d‖ ^ 2) = μ * 0 :=
    congrArg (fun r : ℝ => μ * r) hinner
  linarith only [hstationary, h]

private theorem multiplier [CompleteSpace F] (B : F →L[ℝ] G) (c : G) (y : F) (hy : y ≠ 0)
    (hmin : ∀ z : F, ‖z‖ = ‖y‖ → ‖B y - c‖ ^ 2 ≤ ‖B z - c‖ ^ 2) :
    ∃ μ : ℝ, ∀ v : F, ⟪B y - c, B v⟫_ℝ + μ * ⟪y, v⟫_ℝ = 0 := by
  have hglobal : IsMinOn (fun z : F => ‖B z - c‖ ^ 2)
      {z : F | ‖z‖ ^ 2 = ‖y‖ ^ 2} y :=
    isMinOn_iff.mpr (fun z hz => hmin z ((sq_eq_sq₀ (norm_nonneg z) (norm_nonneg y)).mp hz))
  have hderiv : HasStrictFDerivAt (fun z : F => ‖B z - c‖ ^ 2)
      ((2 • innerSL ℝ (B y - c)).comp B) y :=
    (hasStrictFDerivAt_norm_sq (B y - c)).comp y (B.hasStrictFDerivAt.sub_const c)
  obtain ⟨a, b, hab, heq⟩ :=
    hglobal.isExtr.localize.exists_multipliers_of_hasStrictFDerivAt_1d
      (hasStrictFDerivAt_norm_sq y) hderiv
  have hlinear (v : F) : a * ⟪y, v⟫_ℝ + b * ⟪B y - c, B v⟫_ℝ = 0 := by
    have hv := congrArg (fun L : F →L[ℝ] ℝ => L v) heq
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply,
      innerSL_apply_apply, smul_eq_mul, two_nsmul] at hv
    linarith only [hv]
  have hb : b ≠ 0 := by
    intro hb
    have h := hlinear y
    rw [hb, zero_mul, add_zero] at h
    exact hab (by simp [(mul_eq_zero.mp h).resolve_right (real_inner_self_pos.mpr hy).ne', hb])
  refine ⟨a / b, fun v => ?_⟩
  apply (mul_right_inj' hb).mp
  rw [mul_zero, mul_add, ← mul_assoc, mul_div_cancel₀ a hb]
  linarith only [hlinear v]

private theorem shifted_nonneg (B : F →L[ℝ] G) (c : G) (y : F) (hy : y ≠ 0)
    (hmin : ∀ z : F, ‖z‖ = ‖y‖ → ‖B y - c‖ ^ 2 ≤ ‖B z - c‖ ^ 2)
    (μ : ℝ) (hstationary : ∀ v : F, ⟪B y - c, B v⟫_ℝ + μ * ⟪y, v⟫_ℝ = 0) :
    ∀ v : F, 0 ≤ ‖B v‖ ^ 2 + μ * ‖v‖ ^ 2 := by
  have chord (v : F) (hv : ⟪y, v⟫_ℝ ≠ 0) : 0 ≤ ‖B v‖ ^ 2 + μ * ‖v‖ ^ 2 := by
    have hv0 : v ≠ 0 := by
      intro hz
      exact hv (by simp [hz])
    let t : ℝ := -(2 * ⟪y, v⟫_ℝ) / ‖v‖ ^ 2
    have ht0 : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hv))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0))
    have ht : t * ‖v‖ ^ 2 = -(2 * ⟪y, v⟫_ℝ) :=
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0))
    have hscale : ‖(t : ℝ)‖ ^ 2 = t ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hlevel : ‖y + t • v‖ = ‖y‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      calc
        ‖y + t • v‖ ^ 2 = ‖y‖ ^ 2 + t * (2 * ⟪y, v⟫_ℝ + t * ‖v‖ ^ 2) := by
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, hscale]
          ring
        _ = ‖y‖ ^ 2 := by rw [ht, add_neg_cancel, mul_zero, add_zero]
    have h := sub_nonneg.mpr (hmin _ hlevel)
    rw [objective_gap B c y (t • v) μ (hstationary _) hlevel, map_smul] at h
    simp only [norm_smul, mul_pow, hscale] at h
    have hprod : 0 ≤ t ^ 2 * (‖B v‖ ^ 2 + μ * ‖v‖ ^ 2) := by
      convert h using 1
      ring
    exact nonneg_of_mul_nonneg_right hprod (sq_pos_of_ne_zero ht0)
  intro v
  by_cases hv : ⟪y, v⟫_ℝ = 0
  · let S : Set ℝ := {s | 0 ≤ ‖B (v + s • y)‖ ^ 2 + μ * ‖v + s • y‖ ^ 2}
    have hS : IsClosed S := isClosed_le continuous_const (by fun_prop)
    have hsub : ({0} : Set ℝ)ᶜ ⊆ S := by
      intro s hs
      have hs0 : s ≠ 0 := by simpa using hs
      apply chord
      rw [inner_add_right, real_inner_smul_right, hv, zero_add]
      exact mul_ne_zero hs0 (real_inner_self_pos.mpr hy).ne'
    have hzero : (0 : ℝ) ∈ closure (({0} : Set ℝ)ᶜ) := by
      rw [closure_compl_singleton]
      exact mem_univ _
    have h := closure_minimal hsub hS hzero
    simpa [S] using h
  · exact chord v hv

private theorem sphere_certificate [CompleteSpace F] (B : F →L[ℝ] G) (c : G) (g : ℝ) (y : F)
    (hy : ‖y‖ = g) :
    (∀ z : F, ‖z‖ = g → ‖B y - c‖ ^ 2 ≤ ‖B z - c‖ ^ 2) ↔
      g = 0 ∨ ∃ μ : ℝ,
        (∀ v : F, ⟪B y - c, B v⟫_ℝ + μ * ⟪y, v⟫_ℝ = 0) ∧
        (∀ v : F, 0 ≤ ‖B v‖ ^ 2 + μ * ‖v‖ ^ 2) := by
  subst g
  constructor
  · intro hmin
    by_cases hy0 : y = 0
    · exact Or.inl (by simp [hy0])
    · obtain ⟨μ, hstationary⟩ := multiplier B c y hy0 hmin
      exact Or.inr ⟨μ, hstationary, shifted_nonneg B c y hy0 hmin μ hstationary⟩
  · rintro (hy0 | ⟨μ, hstationary, hnonneg⟩) z hz
    · rw [norm_eq_zero.mp hy0, norm_eq_zero.mp (hz.trans hy0)]
    · have hsum : y + (z - y) = z := by abel
      have hlevel : ‖y + (z - y)‖ = ‖y‖ := by simpa only [hsum] using hz
      have heq := objective_gap B c y (z - y) μ (hstationary _) hlevel
      rw [hsum] at heq
      exact sub_nonneg.mp (heq ▸ hnonneg (z - y))

private theorem residual_decomposition [FiniteDimensional ℝ G]
    (A₁ : E →ₗ[ℝ] G) (A₂ : F →ₗ[ℝ] G) (b : G) (x : E) (y : F) :
    ‖A₁ x + A₂ y - b‖ ^ 2 =
      ‖A₁ x - A₁.range.starProjection (b - A₂ y)‖ ^ 2 +
        ‖A₁.rangeᗮ.starProjection (A₂ y) - A₁.rangeᗮ.starProjection b‖ ^ 2 := by
  let K := A₁.range
  let w := b - A₂ y
  have hx : A₁ x - K.starProjection w ∈ K :=
    K.sub_mem ⟨x, rfl⟩ (K.starProjection_apply_mem w)
  have hi := K.starProjection_inner_eq_zero w (A₁ x - K.starProjection w) hx
  change ‖A₁ x + A₂ y - b‖ ^ 2 =
    ‖A₁ x - K.starProjection w‖ ^ 2 + ‖Kᗮ.starProjection (A₂ y) - Kᗮ.starProjection b‖ ^ 2
  have hQ : Kᗮ.starProjection (A₂ y) - Kᗮ.starProjection b = -(w - K.starProjection w) := by
    rw [← map_sub, show A₂ y - b = -w by dsimp [w]; abel, map_neg,
      K.starProjection_orthogonal_val]
  rw [hQ, norm_neg]
  rw [show A₁ x + A₂ y - b = (A₁ x - K.starProjection w) - (w - K.starProjection w) by
    dsimp [w]; abel, norm_sub_sq_real, real_inner_comm (w - K.starProjection w) _, hi]
  ring

end OMA.P_mo_47025

open OMA.P_mo_47025

theorem OMA.solution : type_of% @OMA.S_mo_47025.main := by
  intro E F G _ _ _ _ _ _ _ _ _ A₁ A₂ b g
  dsimp only
  let P := A₁.range.starProjection
  let Q := A₁.rangeᗮ.starProjection
  let B := Q.comp A₂.toContinuousLinearMap
  let c := Q b
  let f : F → ℝ := fun y => ‖B y - c‖ ^ 2
  have hdecomp (x : E) (y : F) :
      ‖A₁ x + A₂ y - b‖ ^ 2 = ‖A₁ x - P (b - A₂ y)‖ ^ 2 + f y :=
    residual_decomposition A₁ A₂ b x y
  have hpreimage (y : F) : ∃ x : E, A₁ x = P (b - A₂ y) :=
    A₁.range.starProjection_apply_mem _
  have hbest (x : E) (y : F) :
      IsBestFit A₁ A₂ b g x y ↔
        ‖y‖ = g ∧ A₁ x = P (b - A₂ y) ∧ ∀ z : F, ‖z‖ = g → f y ≤ f z := by
    constructor
    · rintro ⟨hy, hmin⟩
      have hcompare (u : E) (v : F) (hv : ‖v‖ = g) :
          ‖A₁ x - P (b - A₂ y)‖ ^ 2 + f y ≤ ‖A₁ u - P (b - A₂ v)‖ ^ 2 + f v := by
        rw [← hdecomp, ← hdecomp]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin u v hv)
      obtain ⟨u, hu⟩ := hpreimage y
      have hfit := hcompare u y hy
      rw [hu, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hfit
      have hproj : A₁ x = P (b - A₂ y) := by
        apply sub_eq_zero.mp
        apply norm_eq_zero.mp
        have hsq : ‖A₁ x - P (b - A₂ y)‖ ^ 2 = 0 := by
          linarith only [hfit, sq_nonneg ‖A₁ x - P (b - A₂ y)‖]
        exact (sq_eq_sq₀ (norm_nonneg _) (le_refl (0 : ℝ))).mp (by simpa using hsq)
      refine ⟨hy, hproj, fun z hz => ?_⟩
      obtain ⟨v, hv⟩ := hpreimage z
      simpa only [hproj, hv, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] using
        hcompare v z hz
    · rintro ⟨hy, hx, hmin⟩
      refine ⟨hy, fun u z hz => ?_⟩
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hdecomp, hdecomp, hx, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
      exact (hmin z hz).trans (le_add_of_nonneg_left (sq_nonneg _))
  constructor
  · rintro ⟨z, hz⟩
    have hcont : Continuous f := by unfold f; fun_prop
    have hnonempty : (Metric.sphere (0 : F) g).Nonempty :=
      ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hz⟩
    obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : F) g).exists_isMinOn hnonempty hcont.continuousOn
    obtain ⟨x, hx⟩ := hpreimage y
    refine ⟨x, y, (hbest x y).mpr ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hy, hx, ?_⟩⟩
    intro v hv
    exact isMinOn_iff.mp hmin v (by simpa [Metric.mem_sphere, dist_zero_right] using hv)
  · intro x y
    rw [hbest]
    constructor
    · rintro ⟨hy, hx, hmin⟩
      exact ⟨hy, hx, (sphere_certificate B c g y hy).mp hmin⟩
    · rintro ⟨hy, hx, hcert⟩
      exact ⟨hy, hx, (sphere_certificate B c g y hy).mpr hcert⟩
