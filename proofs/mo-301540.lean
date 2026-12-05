import OMAStatements.S_mo_301540
import Mathlib
open MeasureTheory ProbabilityTheory OMA.S_mo_301540
private theorem calcMom (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hf : Measurable f) (h1 : Integrable f μ) (h2 : Integrable (fun x => f x ^ 2) μ) (n : ℕ) :
    let P := Measure.pi (fun _ : Fin n => μ)
    let a := ∫ x, f x ∂μ
    let b := ∫ x, f x ^ 2 ∂μ
    (∫ x, avg f n x ∂P) = n * a / (n + 1 : ℝ) ∧
    (∫ x, avg f n x ^ 2 ∂P) = (n * b + n * (n - 1 : ℝ) * a^2) / (n + 1 : ℝ)^2 := by
  dsimp only
  let P := Measure.pi (fun _ : Fin n => μ)
  let X (i : Fin n) (x : Fin n → ℝ) := f (x i)
  let a := ∫ x, f x ∂μ
  let b := ∫ x, f x ^ 2 ∂μ
  have mp := measurePreserving_eval (fun _ : Fin n => μ)
  have hi (i) : Integrable (X i) P := (mp i).integrable_comp_of_integrable h1
  have evalInt (g : ℝ → ℝ) (hg : Measurable g) (i : Fin n) : ∫ x, g (x i) ∂P = ∫ x, g x ∂μ := by
    conv_rhs => rw [← (mp i).map_eq, integral_map (mp i).measurable.aemeasurable (hg.aestronglyMeasurable)]
  have hm (i) : ∫ x, X i x ∂P = a := evalInt f hf i
  have indep : iIndepFun X P := iIndepFun_pi (fun _ => hf.aemeasurable)
  have hij (i j) : Integrable (fun x => X i x * X j x) P := by
    by_cases h : i = j
    · subst j; simpa only [X, ← sq, Function.comp_def, Function.eval] using (mp i).integrable_comp_of_integrable h2
    · exact (indep.indepFun h).integrable_mul (hi i) (hi j)
  have mij (i j) : ∫ x, X i x * X j x ∂P = (if i = j then b - a^2 else 0) + a^2 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, sub_add_cancel]; simpa only [← sq] using evalInt (fun t => f t ^ 2) (hf.pow_const 2) i
    · rw [if_neg h, zero_add, sq, ← hm i]
      conv_rhs => rhs; rw [hm i, ← hm j]
      exact (indep.indepFun h).integral_mul_eq_mul_integral (hi i).aestronglyMeasurable (hi j).aestronglyMeasurable
  constructor
  · change (∫ x, (∑ i, X i x) / (n + 1 : ℝ) ∂P) = _
    rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
    simp [hm, a]
  · change (∫ x, ((∑ i, X i x) / (n + 1 : ℝ)) ^ 2 ∂P) = _
    simp_rw [div_pow, sq (∑ _, _), Finset.sum_mul, Finset.mul_sum]
    rw [integral_div, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hij i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hij _ j), mij, Finset.sum_add_distrib]
    simp [a,b]; ring

private theorem coeff : (∑' n : ℕ, ((1:ℝ) / n.factorial - 1 / (n+1).factorial)) = 1 := by
  have hs := Real.summable_pow_div_factorial (1 : ℝ)
  simp only [one_pow] at hs
  have ht := (summable_nat_add_iff 1).2 hs
  rw [hs.tsum_sub ht]
  have he := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one] at he
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_301540.main := by
  intro d _ hp f hf h1 h2
  dsimp only
  have M := calcMom (intensity d) f hf h1 h2
  constructor
  · unfold OMA.S_mo_301540.moment
    simp_rw [pow_one, (M _).1]
    calc
      _ = ∑' n : ℕ, (Real.exp (-1) * (∫ x, f x ∂intensity d)) * (1 / (n.factorial : ℝ) - 1 / ((n+1).factorial : ℝ)) := by
        apply tsum_congr; intro n
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp; ring
      _ = _ := by rw [tsum_mul_left, coeff, mul_one]
  · unfold OMA.S_mo_301540.moment
    apply tsum_congr; intro n; rw [(M n).2]; ring
