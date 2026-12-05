import OMAStatements.S_mo_455023
import Mathlib

/-!
Disproof of MathOverflow 455023 (mo-455023).

We construct an explicit counterexample in dimension d = 1:
- F(y) = y / (1 + y), which satisfies F(0) = 0, F >= 0, increasing, C^1, and 1-Lipschitz on [0, infty).
- u(x) = 10 * 1_{[-pi/6, pi/6]}(x_0) + 1_{[pi/2, 3*pi/2]}(x_0), which is nonnegative and in L^1(R).
- xi = (1).

Then:
- u_hat(xi) = 10 * 1 + 1 * (-2) = 8,
- (F o u)_hat(xi) = (10 / 11) * 1 + (1 / 2) * (-2) = -1 / 11,
- Re(conj(u_hat(xi)) * (F o u)_hat(xi)) = -8 / 11 < 0.
-/

namespace MO455023Disproof

noncomputable def e1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  left_inv x := by
    ext i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg (x 0))]
    rfl

lemma e1_apply (x : EuclideanSpace ℝ (Fin 1)) : e1 x = x 0 := rfl

noncomputable def ξ₀ : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))

lemma inner_ξ₀ (x : EuclideanSpace ℝ (Fin 1)) : inner ℝ x ξ₀ = e1 x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, e1_apply]
  simp [ξ₀, WithLp.ofLp_toLp]

noncomputable def F (y : ℝ) : ℝ := y / (1 + y)

lemma F_zero : F 0 = 0 := by
  simp [F]

lemma F_nonneg : ∀ y ≥ 0, 0 ≤ F y := by
  intro y hy
  exact div_nonneg hy (by linarith)

lemma F_mono : MonotoneOn F (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
  dsimp [F]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma F_contDiff : ContDiffOn ℝ 1 F (Set.Ici 0) := by
  change ContDiffOn ℝ 1 (fun y : ℝ => y / (1 + y)) (Set.Ici 0)
  refine contDiffOn_fun_id.fun_div (contDiffOn_const.add contDiffOn_fun_id) ?_
  intro y hy
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  linarith

lemma F_lipschitz : LipschitzOnWith 1 F (Set.Ici 0) := by
  refine LipschitzOnWith.mk_one ?_
  intro a ha b hb
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  have hb0 : 0 ≤ b := Set.mem_Ici.mp hb
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  have hprod : 1 ≤ (1 + a) * (1 + b) := by nlinarith
  rw [Real.dist_eq, Real.dist_eq]
  dsimp [F]
  have hsub : a / (1 + a) - b / (1 + b) = (a - b) / ((1 + a) * (1 + b)) := by
    rw [eq_div_iff (mul_ne_zero ha1.ne' hb1.ne'), sub_mul]
    rw [← mul_assoc, div_mul_cancel₀ _ ha1.ne', mul_comm (1 + a) (1 + b),
        ← mul_assoc, div_mul_cancel₀ _ hb1.ne']
    ring
  rw [hsub, abs_div, abs_of_pos (mul_pos ha1 hb1)]
  exact div_le_self (abs_nonneg (a - b)) hprod

def I1 : Set ℝ := Set.Icc (-Real.pi / 6) (Real.pi / 6)

def I2 : Set ℝ := Set.Icc (Real.pi / 2) (3 * Real.pi / 2)

lemma measurableSet_I1 : MeasurableSet I1 := measurableSet_Icc

lemma measurableSet_I2 : MeasurableSet I2 := measurableSet_Icc

lemma I1_disjoint_I2 : Disjoint I1 I2 := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith [ht1.2, ht2.1]

noncomputable def stepFun (c1 c2 : ℝ) (t : ℝ) : ℝ :=
  I1.indicator (fun _ => c1) t + I2.indicator (fun _ => c2) t

lemma F_comp_step (t : ℝ) :
    F (stepFun 10 1 t) = stepFun (10 / 11) (1 / 2) t := by
  by_cases h1 : t ∈ I1
  · have h2 : t ∉ I2 := Set.disjoint_left.mp I1_disjoint_I2 h1
    simp only [stepFun, F, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    norm_num
  · by_cases h2 : t ∈ I2
    · simp only [stepFun, F, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
      norm_num
    · simp only [stepFun, F, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      norm_num

lemma integrable_indicator_Icc_const (a b c : ℝ) :
    MeasureTheory.Integrable ((Set.Icc a b).indicator (fun _ : ℝ => c)) := by
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  exact MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Icc])

lemma integrable_stepFun (c1 c2 : ℝ) : MeasureTheory.Integrable (stepFun c1 c2) :=
  (integrable_indicator_Icc_const (-Real.pi / 6) (Real.pi / 6) c1).add
    (integrable_indicator_Icc_const (Real.pi / 2) (3 * Real.pi / 2) c2)

noncomputable def u : EuclideanSpace ℝ (Fin 1) → ℝ := stepFun 10 1 ∘ e1

lemma u_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ u x := by
  apply add_nonneg
  · exact Set.indicator_nonneg (fun _ _ => by norm_num) (e1 x)
  · exact Set.indicator_nonneg (fun _ _ => by norm_num) (e1 x)

lemma u_integrable : MeasureTheory.Integrable u :=
  e1.measurePreserving.integrable_comp_of_integrable (integrable_stepFun 10 1)

lemma Fu_eq : F ∘ u = stepFun (10 / 11) (1 / 2) ∘ e1 := by
  ext x
  exact F_comp_step (e1 x)

lemma Fu_integrable : MeasureTheory.Integrable (F ∘ u) := by
  rw [Fu_eq]
  exact e1.measurePreserving.integrable_comp_of_integrable (integrable_stepFun (10 / 11) (1 / 2))

lemma indicator_const_mul_exp (s : Set ℝ) (c t : ℝ) :
    (s.indicator (fun _ => c) t : ℂ) * Complex.exp (-Complex.I * (t : ℂ)) =
      s.indicator (fun x : ℝ => (c : ℂ) * Complex.exp (-Complex.I * (x : ℂ))) t := by
  by_cases ht : t ∈ s <;> simp [ht]

lemma integrable_indicator_Icc_exp (a b c : ℝ) :
    MeasureTheory.Integrable
      ((Set.Icc a b).indicator (fun t : ℝ => (c : ℂ) * Complex.exp (-Complex.I * (t : ℂ)))) := by
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  have hcont : Continuous (fun t : ℝ => (c : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  exact hcont.continuousOn.integrableOn_Icc

lemma integrable_indicator_I1_exp (c : ℝ) :
    MeasureTheory.Integrable
      (I1.indicator (fun t : ℝ => (c : ℂ) * Complex.exp (-Complex.I * (t : ℂ)))) :=
  integrable_indicator_Icc_exp (-Real.pi / 6) (Real.pi / 6) c

lemma integrable_indicator_I2_exp (c : ℝ) :
    MeasureTheory.Integrable
      (I2.indicator (fun t : ℝ => (c : ℂ) * Complex.exp (-Complex.I * (t : ℂ)))) :=
  integrable_indicator_Icc_exp (Real.pi / 2) (3 * Real.pi / 2) c

lemma exp_neg_I_mul_ofReal (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ)) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
  have h : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
  push_cast
  ring

lemma integral_Icc_exp {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Icc a b, Complex.exp (-Complex.I * (t : ℂ)) =
      (Complex.exp (-Complex.I * (b : ℂ)) - Complex.exp (-Complex.I * (a : ℂ))) / (-Complex.I) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact integral_exp_mul_complex (neg_ne_zero.mpr Complex.I_ne_zero)

lemma integral_I1_exp :
    ∫ t in I1, Complex.exp (-Complex.I * (t : ℂ)) = 1 := by
  have hab : -Real.pi / 6 ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  have hneg : (-Real.pi / 6 : ℝ) = -(Real.pi / 6) := by ring
  rw [I1, integral_Icc_exp hab, exp_neg_I_mul_ofReal, exp_neg_I_mul_ofReal]
  rw [hneg, Real.cos_neg, Real.sin_neg, Real.sin_pi_div_six]
  have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  rw [div_eq_iff hI]
  push_cast
  ring

lemma integral_I2_exp :
    ∫ t in I2, Complex.exp (-Complex.I * (t : ℂ)) = -2 := by
  have hab : Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have h3 : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
  rw [I2, integral_Icc_exp hab, exp_neg_I_mul_ofReal, exp_neg_I_mul_ofReal]
  rw [h3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  rw [div_eq_iff hI]
  push_cast
  ring

lemma fourierHat_step (c1 c2 : ℝ) :
    OMA.S_mo_455023.fourierHat (stepFun c1 c2 ∘ e1) ξ₀ = ((c1 - 2 * c2 : ℝ) : ℂ) := by
  unfold OMA.S_mo_455023.fourierHat
  simp_rw [Function.comp_apply, inner_ξ₀]
  have hcomp := e1.measurePreserving.integral_comp e1.toMeasurableEquiv.measurableEmbedding
    (fun t : ℝ => (stepFun c1 c2 t : ℂ) * Complex.exp (-Complex.I * (t : ℂ)))
  rw [hcomp]
  have hsplit :
      (fun t : ℝ => (stepFun c1 c2 t : ℂ) * Complex.exp (-Complex.I * (t : ℂ))) =
      fun t : ℝ =>
        I1.indicator (fun s : ℝ => (c1 : ℂ) * Complex.exp (-Complex.I * (s : ℂ))) t +
        I2.indicator (fun s : ℝ => (c2 : ℂ) * Complex.exp (-Complex.I * (s : ℂ))) t := by
    ext t
    simp only [stepFun, Complex.ofReal_add, add_mul]
    congr 1
    · by_cases ht : t ∈ I1 <;> simp [ht]
    · by_cases ht : t ∈ I2 <;> simp [ht]
  rw [hsplit, MeasureTheory.integral_add
    (integrable_indicator_I1_exp c1) (integrable_indicator_I2_exp c2)]
  rw [MeasureTheory.integral_indicator measurableSet_I1,
      MeasureTheory.integral_indicator measurableSet_I2]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [integral_I1_exp, integral_I2_exp]
  push_cast
  ring

lemma fourierHat_u : OMA.S_mo_455023.fourierHat u ξ₀ = ((8 : ℝ) : ℂ) := by
  rw [u, fourierHat_step 10 1]
  congr 1
  norm_num

lemma fourierHat_Fu : OMA.S_mo_455023.fourierHat (F ∘ u) ξ₀ = ((-1 / 11 : ℝ) : ℂ) := by
  rw [Fu_eq, fourierHat_step (10 / 11) (1 / 2)]
  congr 1
  norm_num

end MO455023Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455023.main) := by
  intro h
  have hineq := h 1 le_rfl MO455023Disproof.F 1
    MO455023Disproof.F_zero
    MO455023Disproof.F_nonneg
    MO455023Disproof.F_mono
    MO455023Disproof.F_contDiff
    MO455023Disproof.F_lipschitz
    MO455023Disproof.u
    MO455023Disproof.u_nonneg
    MO455023Disproof.u_integrable
    MO455023Disproof.Fu_integrable
    MO455023Disproof.ξ₀
  rw [MO455023Disproof.fourierHat_u, MO455023Disproof.fourierHat_Fu] at hineq
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at hineq
  norm_num at hineq
