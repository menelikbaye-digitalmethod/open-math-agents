import OMAStatements.S_mo_383262
import Mathlib

/-!
Proof of `OMA.S_mo_383262.main`: for complex `a i` and probability weights `p i`,
`∑ i, p i * ‖a i‖ ≤ ∑ i, ∑ j, ‖a i + a j‖ * (p i * p j)`.

The real case is proved by splitting the indices by the sign of `x i` and using one triangle
inequality for the mixed pairs. The complex case follows by applying the real case to the
component of each `a i` in the direction of angle `θ` and integrating over `θ` in `[0, 2π]`:
the integral of the absolute value of that component is a positive constant times the norm.
-/

namespace OMAProof.M383262

open Finset

theorem t_mul_le_abs (t s : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) : t * s ≤ |s| := by
  rcases abs_cases s with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [h] <;> nlinarith

/-- The real case: split the indices by the sign of `x i`. -/
theorem real_case (n : ℕ) (x p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∑ i, p i * |x i| ≤ ∑ i, ∑ j, |x i + x j| * (p i * p j) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℝ, ∀ i, e i = if 0 ≤ x i then 1 else 0 := ⟨_, fun _ => rfl⟩
  have he0 : ∀ i, 0 ≤ e i := fun i => by rw [he]; split_ifs <;> norm_num
  have he1 : ∀ i, e i ≤ 1 := fun i => by rw [he]; split_ifs <;> norm_num
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ i, p i * e i := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ i, p i * (1 - e i) := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = ∑ i, p i * e i * |x i| := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ∑ i, p i * (1 - e i) * |x i| := ⟨_, rfl⟩
  have hAB : A + B = 1 := by
    have h : A + B = ∑ i, p i := by
      rw [hA, hB, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, hsum]
  have hαβ : α + β = ∑ i, p i * |x i| := by
    rw [hα, hβ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hA0 : 0 ≤ A := by
    rw [hA]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (he0 i)
  have hB0 : 0 ≤ B := by
    rw [hB]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by linarith [he1 i])
  have hα0 : 0 ≤ α := by
    rw [hα]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hp i) (he0 i)) (abs_nonneg _)
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hp i) (by linarith [he1 i])) (abs_nonneg _)
  have point : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → ∀ i j,
      e i * e j * (|x i| + |x j|) + (1 - e i) * (1 - e j) * (|x i| + |x j|)
        + t * (e i * (1 - e j) * (|x i| - |x j|) + (1 - e i) * e j * (|x j| - |x i|))
        ≤ |x i + x j| := by
    intro t ht1 ht2 i j
    rw [he i, he j]
    by_cases hi : 0 ≤ x i <;> by_cases hj : 0 ≤ x j
    · rw [if_pos hi, if_pos hj, abs_of_nonneg hi, abs_of_nonneg hj,
        abs_of_nonneg (add_nonneg hi hj)]
      nlinarith
    · rw [if_pos hi, if_neg hj, abs_of_nonneg hi, abs_of_neg (not_le.mp hj)]
      have := t_mul_le_abs t (x i + x j) ht1 ht2
      nlinarith
    · rw [if_neg hi, if_pos hj, abs_of_neg (not_le.mp hi), abs_of_nonneg hj]
      have := t_mul_le_abs t (x i + x j) ht1 ht2
      nlinarith
    · rw [if_neg hi, if_neg hj, abs_of_neg (not_le.mp hi), abs_of_neg (not_le.mp hj),
        abs_of_neg (add_neg (not_le.mp hi) (not_le.mp hj))]
      nlinarith
  have sumbound : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      (α * A + A * α) + (β * B + B * β) + t * ((α * B - A * β) + (B * α - β * A))
        ≤ ∑ i, ∑ j, |x i + x j| * (p i * p j) := by
    intro t ht1 ht2
    have key : (α * A + A * α) + (β * B + B * β) + t * ((α * B - A * β) + (B * α - β * A))
        = ∑ i, ∑ j, (e i * e j * (|x i| + |x j|) + (1 - e i) * (1 - e j) * (|x i| + |x j|)
          + t * (e i * (1 - e j) * (|x i| - |x j|) + (1 - e i) * e j * (|x j| - |x i|)))
          * (p i * p j) := by
      rw [hα, hA, hβ, hB]
      simp only [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [key]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (point t ht1 ht2 i j) (mul_nonneg (hp i) (hp j))
  rw [← hαβ]
  have hB' : B = 1 - A := by linarith
  rcases le_total 0 (B * α - A * β) with hD | hD
  · have h := sumbound 1 (by norm_num) (by norm_num)
    rw [hB'] at h hD
    nlinarith [mul_nonneg hA0 hD, mul_nonneg (sq_nonneg (2 * A - 1)) (add_nonneg hα0 hβ0)]
  · have h := sumbound (-1) (by norm_num) (by norm_num)
    have hB1 : 0 ≤ 1 - A := by linarith
    rw [hB'] at h hD
    nlinarith [mul_nonneg hB1 (neg_nonneg.mpr hD),
      mul_nonneg (sq_nonneg (2 * A - 1)) (add_nonneg hα0 hβ0)]

/-- The component of `z` in the direction of angle `θ`. -/
noncomputable def proj (θ : ℝ) (z : ℂ) : ℝ := z.re * Real.cos θ + z.im * Real.sin θ

theorem proj_add (θ : ℝ) (z w : ℂ) : proj θ (z + w) = proj θ z + proj θ w := by
  simp only [proj, Complex.add_re, Complex.add_im]; ring

theorem cont_proj (z : ℂ) : Continuous fun θ : ℝ => proj θ z := by
  unfold proj; fun_prop

/-- The integral of `|cos|` over a period. -/
noncomputable def cst : ℝ := ∫ θ in (0:ℝ)..2 * Real.pi, |Real.cos θ|

theorem cst_pos : 0 < cst := by
  unfold cst
  have hc : Continuous fun θ : ℝ => |Real.cos θ| := Real.continuous_cos.abs
  have h1 : 0 < ∫ θ in (0:ℝ)..1, |Real.cos θ| := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    · intro x hx
      exact abs_pos.mpr (ne_of_gt (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_gt_three]⟩))
    · norm_num
  refine lt_of_lt_of_le h1 ?_
  apply intervalIntegral.integral_mono_interval (le_refl 0) (by norm_num)
    (by linarith [Real.pi_gt_three])
  · exact Filter.Eventually.of_forall fun x => abs_nonneg _
  · exact hc.intervalIntegrable _ _

/-- Averaging the absolute value of the components over all directions recovers the norm. -/
theorem integral_proj (z : ℂ) :
    ∫ θ in (0:ℝ)..2 * Real.pi, |proj θ z| = cst * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp [proj]
  · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hre : z.re = ‖z‖ * Real.cos z.arg := by
      rw [Complex.cos_arg hz]; field_simp
    have him : z.im = ‖z‖ * Real.sin z.arg := by
      rw [Complex.sin_arg]; field_simp
    have h1 : ∀ θ : ℝ, |proj θ z| = ‖z‖ * |Real.cos (θ - z.arg)| := by
      intro θ
      have h2 : proj θ z = ‖z‖ * Real.cos (θ - z.arg) := by
        unfold proj
        rw [Real.cos_sub]
        conv_lhs => rw [hre, him]
        ring
      rw [h2, abs_mul, abs_of_pos hr]
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, mul_comm]
    congr 1
    have hper : Function.Periodic (fun x : ℝ => |Real.cos x|) (2 * Real.pi) := by
      intro x; simp only [Real.cos_add_two_pi]
    rw [intervalIntegral.integral_comp_sub_right (fun x => |Real.cos x|) z.arg]
    have h3 := hper.intervalIntegral_add_eq (0 - z.arg) 0
    have e : 2 * Real.pi - z.arg = 0 - z.arg + 2 * Real.pi := by ring
    rw [e, h3, zero_add, cst]

theorem main_proof (n : ℕ) (a : Fin n → ℂ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    ∑ i, p i * ‖a i‖ ≤ ∑ i, ∑ j, ‖a i + a j‖ * (p i * p j) := by
  refine le_of_mul_le_mul_left ?_ cst_pos
  have c1 : ∀ i, Continuous fun θ : ℝ => p i * |proj θ (a i)| := fun i =>
    continuous_const.mul (cont_proj (a i)).abs
  have c2 : ∀ i j, Continuous fun θ : ℝ => |proj θ (a i) + proj θ (a j)| * (p i * p j) :=
    fun i j => ((cont_proj (a i)).add (cont_proj (a j))).abs.mul continuous_const
  have L : cst * ∑ i, p i * ‖a i‖
      = ∫ θ in (0:ℝ)..2 * Real.pi, ∑ i, p i * |proj θ (a i)| := by
    rw [intervalIntegral.integral_finsetSum fun i _ => (c1 i).intervalIntegrable _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_proj]; ring
  have R : cst * ∑ i, ∑ j, ‖a i + a j‖ * (p i * p j)
      = ∫ θ in (0:ℝ)..2 * Real.pi, ∑ i, ∑ j, |proj θ (a i) + proj θ (a j)| * (p i * p j) := by
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => c2 i j).intervalIntegrable _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (c2 i j).intervalIntegrable _ _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← proj_add]
    rw [intervalIntegral.integral_mul_const, integral_proj]; ring
  rw [L, R]
  apply intervalIntegral.integral_mono_on (by positivity)
  · exact (continuous_finsetSum _ fun i _ => c1 i).intervalIntegrable _ _
  · exact (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => c2 i j).intervalIntegrable _ _
  · intro θ _
    exact real_case n (fun i => proj θ (a i)) p hp hsum

end OMAProof.M383262

theorem OMA.solution : type_of% @OMA.S_mo_383262.main := by
  intro n a p hp hsum
  exact OMAProof.M383262.main_proof n a p hp hsum
