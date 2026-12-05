import OMAStatements.S_mo_273729
import Mathlib

namespace MO273729

open MeasureTheory

abbrev X := EuclideanSpace ℝ (Fin 2)

noncomputable def e (i : Fin 2) : X := EuclideanSpace.single i 1

noncomputable def xs : ℕ → X →L[ℝ] ℝ := fun n =>
  if n = 0 then (1 / 2 : ℝ) • (EuclideanSpace.proj 0 + EuclideanSpace.proj 1)
  else if n = 1 then (1 / 2 : ℝ) • (EuclideanSpace.proj 0 - EuclideanSpace.proj 1)
  else 0

lemma norm_X (x : X) : ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma tsum_xs (x : X) : ∑' n, |xs n x| = |xs 0 x| + |xs 1 x| := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [xs, show n ≠ 0 by omega, show n ≠ 1 by omega]

lemma summ (x : X) : Summable (fun n => |xs n x|) := by
  apply summable_of_ne_finset_zero (s := Finset.range 2)
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  simp [xs, show n ≠ 0 by omega, show n ≠ 1 by omega]

lemma hyp (x : X) : Summable (fun n => |xs n x|) ∧ ∑' n, |xs n x| ≤ ‖x‖ := by
  refine ⟨summ x, ?_⟩
  rw [tsum_xs, norm_X]
  simp only [xs, if_true, show (1 : ℕ) ≠ 0 by omega, if_false, ite_false, ↓reduceIte, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
  have hp : ∀ i, (EuclideanSpace.proj i : X →L[ℝ] ℝ) x = x i := fun i => rfl
  rw [hp, hp]
  set a := x 0
  set b := x 1
  apply Real.le_sqrt_of_sq_le
  rcases abs_cases (1 / 2 * (a + b)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (1 / 2 * (a - b)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rw [h1, h2] <;> nlinarith [sq_nonneg a, sq_nonneg b]

lemma norm_e (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

lemma tsum_e (i : Fin 2) : ∑' n, |xs n (e i)| = 1 := by
  rw [tsum_xs]
  fin_cases i <;> simp [xs, e] <;> norm_num

theorem disproof : ¬ (type_of% @OMA.S_mo_273729.main) := by
  intro h
  letI : MeasurableSpace (X →L[ℝ] ℝ) := borel _
  haveI : BorelSpace (X →L[ℝ] ℝ) := ⟨rfl⟩
  obtain ⟨μ, hμ, hball, hint⟩ := h X xs hyp
  have hae_ball : ∀ᵐ φ ∂μ, φ ∈ Metric.closedBall (0 : X →L[ℝ] ℝ) 1 := ae_iff.2 hball
  have key : ∀ i : Fin 2, ∀ᵐ φ ∂μ, |φ (e i)| = 1 := by
    intro i
    have hle : ∀ᵐ φ ∂μ, |φ (e i)| ≤ 1 := hae_ball.mono fun φ hφ => by
      rw [Metric.mem_closedBall, dist_zero_right] at hφ
      calc |φ (e i)| = ‖φ (e i)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖e i‖ := φ.le_opNorm _
        _ ≤ 1 := by rw [norm_e, mul_one]; exact hφ
    have hmeas : Measurable fun φ : X →L[ℝ] ℝ => |φ (e i)| :=
      (continuous_abs.comp (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous).measurable
    have hI : Integrable (fun φ : X →L[ℝ] ℝ => |φ (e i)|) μ :=
      Integrable.of_bound hmeas.aestronglyMeasurable 1
        (hle.mono fun φ hφ => by rwa [Real.norm_eq_abs, abs_abs])
    have h1 : 1 ≤ ∫ φ, |φ (e i)| ∂μ := tsum_e i ▸ hint (e i)
    have hnn : 0 ≤ᵐ[μ] fun φ : X →L[ℝ] ℝ => 1 - |φ (e i)| :=
      hle.mono fun φ hφ => by simp only [Pi.zero_apply]; linarith
    have hint2 : Integrable (fun φ : X →L[ℝ] ℝ => 1 - |φ (e i)|) μ :=
      (integrable_const 1).sub hI
    have hge : 0 ≤ ∫ φ, (1 - |φ (e i)|) ∂μ := integral_nonneg_of_ae hnn
    have hz : ∫ φ, (1 - |φ (e i)|) ∂μ = 0 := by
      have e1 : ∫ φ, (1 - |φ (e i)|) ∂μ = 1 - ∫ φ, |φ (e i)| ∂μ := by
        rw [integral_sub (integrable_const 1) hI]; simp
      rw [e1] at hge ⊢; linarith
    have := (integral_eq_zero_iff_of_nonneg_ae hnn hint2).1 hz
    filter_upwards [this] with φ hφ
    simp only [Pi.zero_apply] at hφ
    linarith
  have hfalse : ∀ᵐ φ ∂μ, False := by
    filter_upwards [key 0, key 1, hae_ball] with φ h0 h1 hb
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    set a := φ (e 0)
    set b := φ (e 1)
    have ha : a ^ 2 = 1 := by rw [← sq_abs, h0]; norm_num
    have hb2 : b ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
    let v : X := a • e 0 + b • e 1
    have hv : φ v = 2 := by
      simp only [v, map_add, map_smul, smul_eq_mul]
      nlinarith
    have hnv : ‖v‖ = Real.sqrt 2 := by
      rw [norm_X]
      congr 1
      simp [v, e]
      nlinarith
    have hle : |φ v| ≤ Real.sqrt 2 := by
      calc |φ v| = ‖φ v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm _
        _ ≤ 1 * Real.sqrt 2 := by
            rw [hnv]; exact mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 := one_mul _
    rw [hv, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hle
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have := ae_iff.1 hfalse
  simp at this

end MO273729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273729.main) := MO273729.disproof
