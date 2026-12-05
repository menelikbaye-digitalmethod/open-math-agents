import OMAStatements.S_mo_371920
import Mathlib

/-! Disproof: f_k(x,y) = (k+1) c exp(-((k+1)(y-x))⁴) with c = 1/∫exp(-t⁴). These are smooth,
positive probability densities and an approximate identity, but log f_k = const - ((k+1)(y-x))⁴,
so ∂_y∂_x log f_k = 12(k+1)⁴(y-x)², which is 0 on the diagonal. The set of k is empty. -/
open MeasureTheory Filter Topology

namespace MO371920

noncomputable def G (t : ℝ) : ℝ := Real.exp (-t ^ 4)

lemma G_int : Integrable G := by
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (Real.exp (1 / 4))
  have hc : Continuous G := by unfold G; fun_prop
  refine h.mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  unfold G
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [sq_nonneg (t ^ 2 - 1 / 2)]

noncomputable def I0 : ℝ := ∫ t, G t

lemma I0_pos : 0 < I0 := by
  unfold I0 G
  exact integral_exp_pos G_int

noncomputable def ff (k : ℕ) (x y : ℝ) : ℝ := ((k : ℝ) + 1) / I0 * G (((k : ℝ) + 1) * (y - x))

lemma ff_pos (k : ℕ) (x y : ℝ) : 0 < ff k x y := by
  unfold ff G; have := I0_pos; positivity

lemma int_scaled (k : ℕ) (x : ℝ) (h : ℝ → ℝ) :
    ∫ y, ((k : ℝ) + 1) * (G (((k : ℝ) + 1) * (y - x)) * h y) =
      ∫ t, G t * h (t / ((k : ℝ) + 1) + x) := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [integral_const_mul]
  have e1 := integral_sub_right_eq_self
    (fun y => G (((k : ℝ) + 1) * y) * h (y + x)) x (μ := volume)
  simp only [sub_add_cancel] at e1
  rw [e1]
  have e2 : ∫ y, G (((k : ℝ) + 1) * y) * h (y + x) =
      |((k : ℝ) + 1)⁻¹| • ∫ t, G t * h (t / ((k : ℝ) + 1) + x) := by
    rw [← Measure.integral_comp_mul_left (fun t => G t * h (t / ((k : ℝ) + 1) + x))]
    congr 1; funext y; congr 3; field_simp
  rw [e2, abs_of_pos (inv_pos.2 ha), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

lemma log_ff (k : ℕ) (s y : ℝ) :
    Real.log (ff k s y) = Real.log (((k : ℝ) + 1) / I0) - (((k : ℝ) + 1) * (y - s)) ^ 4 := by
  have := I0_pos
  unfold ff G
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring

lemma mixed_zero (k : ℕ) (x : ℝ) : OMA.S_mo_371920.mixedLogDeriv ff k x = 0 := by
  unfold OMA.S_mo_371920.mixedLogDeriv
  set a : ℝ := (k : ℝ) + 1
  have hd : ∀ y, HasDerivAt (fun s => Real.log (ff k s y)) (4 * a * (a * (y - x)) ^ 3) x := by
    intro y
    have e : (fun s => Real.log (ff k s y)) =
        fun s => Real.log (a / I0) - (a * (y - s)) ^ 4 := by
      funext s; exact log_ff k s y
    rw [e]
    have h1 := ((hasDerivAt_pow 4 (a * (y - x))).comp x
      (((hasDerivAt_id x).const_sub y).const_mul a)).const_sub (Real.log (a / I0))
    exact h1.congr_deriv (by norm_num <;> ring)
  have e2 : (fun y => deriv (fun s => Real.log (ff k s y)) x) =
      fun y => 4 * a ^ 4 * (y - x) ^ 3 := by
    funext y; rw [(hd y).deriv]; ring
  rw [e2]
  have h3 := (HasDerivAt.comp (h := fun y => y - x) x (hasDerivAt_pow 3 (x - x)) ((hasDerivAt_id' x).sub_const x)).const_mul
    (4 * a ^ 4)
  have h4 : HasDerivAt (fun y => 4 * a ^ 4 * (y - x) ^ 3) 0 x := by
    exact h3.congr_deriv (by simp)
  exact h4.deriv

theorem final : ¬ (∀ f : ℕ → ℝ → ℝ → ℝ,
      (∀ k, ContDiff ℝ 2 (fun p : ℝ × ℝ => f k p.1 p.2)) →
      (∀ k x y, 0 < f k x y) →
      (∀ k x, MeasureTheory.Integrable (f k x) ∧ ∫ y, f k x y = 1) →
      (∀ (x : ℝ) (φ : ℝ → ℝ), (∀ n : ℕ, ContDiff ℝ n φ) → HasCompactSupport φ →
        Filter.Tendsto (fun k => ∫ y, f k x y * φ y) Filter.atTop (nhds (φ x))) →
      Set.Infinite {k : ℕ | ∃ K : Set ℝ, IsCompact K ∧ 0 < MeasureTheory.volume K ∧
        ∀ᵐ x ∂MeasureTheory.volume, x ∈ K →
          OMA.S_mo_371920.mixedLogDeriv f k x ≠ 0}) := by
  intro H
  have ha : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  have hI := I0_pos
  have hC : ∀ k, ContDiff ℝ 2 (fun p : ℝ × ℝ => ff k p.1 p.2) := by
    intro k; unfold ff G; fun_prop
  have hint : ∀ k x, Integrable (ff k x) ∧ ∫ y, ff k x y = 1 := by
    intro k x
    constructor
    · have := ((G_int.comp_mul_left' (ha k).ne').comp_sub_right x).const_mul
        (((k : ℝ) + 1) / I0)
      exact this
    · have e := int_scaled k x (fun _ => 1)
      simp only [mul_one] at e
      have : ∫ y, ff k x y = (1 / I0) * ∫ y, ((k : ℝ) + 1) * G (((k : ℝ) + 1) * (y - x)) := by
        rw [← integral_const_mul]; congr 1; funext y; unfold ff; ring
      rw [this, e]; unfold I0; exact one_div_mul_cancel hI.ne'
  have happ : ∀ (x : ℝ) (φ : ℝ → ℝ), (∀ n : ℕ, ContDiff ℝ n φ) → HasCompactSupport φ →
      Filter.Tendsto (fun k => ∫ y, ff k x y * φ y) Filter.atTop (nhds (φ x)) := by
    intro x φ hφ hcs
    have hφc : Continuous φ := (hφ 0).continuous
    obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hcs
    have e : ∀ k : ℕ, ∫ y, ff k x y * φ y = (1 / I0) * ∫ t, G t * φ (t / ((k : ℝ) + 1) + x) := by
      intro k
      rw [← int_scaled, ← integral_const_mul]; congr 1; funext y; unfold ff; ring
    simp_rw [e]
    have hlim : Tendsto (fun k : ℕ => ∫ t, G t * φ (t / ((k : ℝ) + 1) + x)) atTop
        (𝓝 (∫ t, G t * φ x)) := by
      apply tendsto_integral_of_dominated_convergence (fun t => G t * M)
      · intro n
        exact (Continuous.mul (by unfold G; fun_prop) (hφc.comp (by fun_prop))).aestronglyMeasurable
      · exact G_int.mul_const M
      · intro n
        refine Eventually.of_forall fun t => ?_
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by unfold G; positivity)]
        exact mul_le_mul_of_nonneg_left (hM _) (by unfold G; positivity)
      · refine Eventually.of_forall fun t => ?_
        apply Tendsto.const_mul
        apply (hφc.tendsto x).comp
        have : Tendsto (fun k : ℕ => t * (1 / ((k : ℝ) + 1)) + x) atTop (𝓝 (t * 0 + x)) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t).add_const x
        have e3 : (fun k : ℕ => t / ((k : ℝ) + 1) + x) = fun k : ℕ => t * (1 / ((k : ℝ) + 1)) + x := by
          funext k; ring
        rw [e3]; convert this using 2; ring
    have hval : (1 / I0) * ∫ t, G t * φ x = φ x := by
      rw [integral_mul_const]
      show 1 / I0 * (I0 * φ x) = φ x
      field_simp
    rw [← hval]
    exact hlim.const_mul _
  have hinf := H ff hC (fun k x y => ff_pos k x y) hint happ
  apply hinf
  convert Set.finite_empty
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro K _ hK hae
  simp only [mixed_zero, ne_eq, not_true_eq_false, imp_false] at hae
  rw [← measure_eq_zero_iff_ae_notMem] at hae
  exact hK.ne' hae

end MO371920
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371920.main) := MO371920.final
