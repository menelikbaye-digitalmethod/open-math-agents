import OMAStatements.S_mo_129103
import Mathlib

/-! Tonelli's theorem followed by factorization under the product law. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
open OMA.S_mo_129103

namespace GaussianQuadrature

private lemma laplace_square {z : ℝ} (hz : 0 < z) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * damp t z) = reciprocalSquare z := by
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hz
  have hreal : (∫ t in Ioi (0 : ℝ), t * Real.exp (-(z*t))) = 1/z^2 := by
    convert hgamma using 1 <;> norm_num [Real.Gamma_two, one_div, inv_pow]
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-(z*t))) (Ioi (0 : ℝ)) :=
    Integrable.of_integral_ne_zero (by rw [hreal]; positivity)
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t : ℝ => t * Real.exp (-(z*t))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
  rw [reciprocalSquare, ← hreal, ofReal_integral_eq_lintegral_ofReal hint hpos]
  apply lintegral_congr
  intro t
  exact (ENNReal.ofReal_mul' (Real.exp_pos _).le).symm

private theorem joint : JointFormula := by
  intro Ω _ P _ H Z hH hZ hpos
  let T := volume.restrict (Ioi (0 : ℝ))
  have hswap : Measurable (fun a : Ω × ℝ =>
      ENNReal.ofReal a.2 * (H a.1 * damp a.2 (Z a.1))) := by
    unfold damp
    fun_prop
  calc
    _ = ∫⁻ x, ∫⁻ t, ENNReal.ofReal t * (H x * damp t (Z x)) ∂T ∂P := by
      apply lintegral_congr
      intro x
      rw [← laplace_square (hpos x), ← lintegral_const_mul (H x) (by unfold damp; fun_prop)]
      apply lintegral_congr
      intro t
      ac_rfl
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal t * (H x * damp t (Z x)) ∂P ∂T :=
      lintegral_lintegral_swap hswap.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro t
      apply lintegral_const_mul
      unfold damp
      fun_prop

private theorem tail_product (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Fin m → ℝ, ∏ i, f (x i) ∂Measure.pi (fun _ : Fin m => μ)) =
      (∫⁻ v, f v ∂μ)^m := by
  let ν := fun _ : Fin m => μ
  have hI := iIndepFun_pi (μ := ν) (X := fun _ => f) (fun _ => hf.aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hI (fun i => by fun_prop)]
  simp_rw [(measurePreserving_eval ν _).lintegral_comp hf]
  simp [ν]

private theorem correlatedGaussian : CorrelatedGaussianFormula := by
  intro n _ C _ b ell diagonal
  apply joint
  · cases diagonal <;> dsimp <;> fun_prop
  · fun_prop
  · intro x
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma damp_add (t u v : ℝ) : damp t (u+v) = damp t u * damp t v := by
  unfold damp
  rw [show -((u+v)*t) = -(u*t) + -(v*t) by ring, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma damp_sum {ι : Type} (s : Finset ι) (t : ℝ) (g : ι → ℝ) :
    damp t (∑ i ∈ s, g i) = ∏ i ∈ s, damp t (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [damp]
  | @insert i s hi ih => simp [hi, damp_add, ih]

private theorem independent : IndependentFormula := by
  intro m μ _ w H hw hwpos hH
  let ν := Measure.pi (fun _ : Fin m => μ)
  let P := iidLaw m μ
  let _ : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure ((μ.prod μ).prod ν))
  have hZ : Measurable (partitionSum m w) := by unfold partitionSum; fun_prop
  have hpos (x : Coordinates m) : 0 < partitionSum m w x := by
    unfold partitionSum
    exact add_pos_of_pos_of_nonneg (add_pos (hwpos _) (hwpos _))
      (Finset.sum_nonneg fun i _ => (hwpos _).le)
  rw [joint _ P (fun x : Coordinates m => H x.1) (partitionSum m w)
    (hH.comp measurable_fst) hZ hpos]
  apply lintegral_congr
  intro t
  let f := fun v => damp t (w v)
  let g := fun z : ℝ × ℝ => H z * damp t (w z.1 + w z.2)
  have hf : Measurable f := by dsimp [f, damp]; fun_prop
  have hg : Measurable g := by dsimp [g, damp]; fun_prop
  have hsplit : (∫⁻ x : Coordinates m, H x.1 * damp t (partitionSum m w x) ∂P) =
      (∫⁻ z, g z ∂μ.prod μ) * (∫⁻ v, f v ∂μ)^m := by
    calc
      _ = ∫⁻ x : Coordinates m, g x.1 * (∏ i, f (x.2 i)) ∂(μ.prod μ).prod ν := by
        apply lintegral_congr
        intro x
        simp only [partitionSum, damp_add, damp_sum, f, g]
        ac_rfl
      _ = _ := by
        rw [lintegral_prod_mul (g := fun u : Fin m → ℝ => ∏ i, f (u i))
          hg.aemeasurable (Finset.measurable_fun_prod _ (fun i _ => hf.comp (measurable_pi_apply i))).aemeasurable]
        rw [tail_product m μ f hf]
  rw [hsplit, lintegral_prod _ hg.aemeasurable]
  simp only [g, f, mul_assoc]

private lemma diagonal_pair (μ : Measure ℝ) (w : ℝ → ℝ) (j : ℝ → ℝ≥0∞)
    (hw : Measurable w) (hj : Measurable j) (t : ℝ) :
    (∫⁻ x, ∫⁻ y, j x * damp t (w x + w y) ∂μ ∂μ) =
      (∫⁻ x, j x * damp t (w x) ∂μ) * ∫⁻ y, damp t (w y) ∂μ := by
  have hf : Measurable (fun y => damp t (w y)) := by unfold damp; fun_prop
  calc
    _ = ∫⁻ x, (j x * damp t (w x)) * (∫⁻ y, damp t (w y) ∂μ) ∂μ := by
      apply lintegral_congr
      intro x
      simp only [damp_add, ← mul_assoc]
      exact lintegral_const_mul _ hf
    _ = _ := lintegral_mul_const _ (hj.mul hf)

private theorem gaussian : GaussianFormula := by
  intro n _ b ell
  let m := 2^n-2
  let μ := gaussianReal 0 (n : ℝ≥0)
  let a := ell/(n : ℝ)
  let w := fun v : ℝ => Real.exp (-b*v)
  let h := fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (a*z.1*z.2-b*(z.1+z.2)))
  let j := fun v : ℝ => ENNReal.ofReal (Real.exp (a*v^2-2*b*v))
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hwpos (v : ℝ) : 0 < w v := Real.exp_pos _
  have hj : Measurable j := by dsimp [j]; fun_prop
  constructor
  · exact independent m μ w h hw hwpos (by dsimp [h]; fun_prop)
  · calc
      _ = _ := independent m μ w (fun z => j z.1) hw hwpos (hj.comp measurable_fst)
      _ = _ := by
        apply lintegral_congr
        intro t
        dsimp only
        rw [diagonal_pair μ w j hw hj t, pow_succ]
        change ENNReal.ofReal t * ((∫⁻ x, j x * damp t (w x) ∂μ) *
          (∫⁻ y, damp t (w y) ∂μ)) * (∫⁻ y, damp t (w y) ∂μ)^m =
          ENNReal.ofReal t * (∫⁻ x, j x * damp t (w x) ∂μ) *
          ((∫⁻ y, damp t (w y) ∂μ)^m * (∫⁻ y, damp t (w y) ∂μ))
        ac_rfl

end GaussianQuadrature

namespace GaussianGibbsBounds

open Finset

theorem replica_lower_bound {ι : Type} [Fintype ι] (x w : ι → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Real.exp (a * (∑ i, w i * x i)^2) ≤
      ∑ i, ∑ j, (w i * w j) * Real.exp (a * x i * x j) := by
  classical
  let W : ι × ι → ℝ := fun p => w p.1 * w p.2
  let V : ι × ι → ℝ := fun p => a * x p.1 * x p.2
  have hW : ∑ p, W p = 1 := by
    simp [W, Fintype.sum_prod_type, ← Finset.mul_sum, hs]
  have hJ := convexOn_exp.map_sum_le
    (t := (univ : Finset (ι × ι))) (w := W) (p := V)
    (fun p _ => mul_nonneg (hw p.1) (hw p.2)) hW (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, Fintype.sum_prod_type, W, V] at hJ
  have hval : a * (∑ i, w i * x i)^2 =
      ∑ i, ∑ j, w i * w j * (a * x i * x j) := by
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hval]
  exact hJ

theorem weighted_energy_bound {ι : Type} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (b : ℝ) :
    let Z := ∑ i, Real.exp (-b * x i)
    let w := fun i => Real.exp (-b * x i) / Z
    Real.exp (b * ∑ i, w i * x i) ≤ Fintype.card ι / Z := by
  classical
  let Z := ∑ i, Real.exp (-b * x i)
  let w := fun i => Real.exp (-b * x i) / Z
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hw : ∑ i, w i = 1 := by
    unfold w
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hJ := convexOn_exp.map_sum_le (t := (univ : Finset ι))
    (w := w) (p := fun i => b * x i)
    (fun i _ => div_nonneg (Real.exp_pos _).le hZ.le) hw (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  change Real.exp (b * ∑ i, w i * x i) ≤ _
  calc
    _ = Real.exp (∑ i, w i * (b * x i)) := by rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intros; ring
    _ ≤ _ := hJ
    _ = _ := by
      have hterm (i : ι) : w i * Real.exp (b * x i) = 1 / Z := by
        unfold w
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        simp
      simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
end GaussianGibbsBounds

theorem OMA.solution : type_of% @OMA.S_mo_129103.main :=
  ⟨GaussianQuadrature.joint, GaussianQuadrature.correlatedGaussian,
    GaussianQuadrature.independent, GaussianQuadrature.gaussian⟩
