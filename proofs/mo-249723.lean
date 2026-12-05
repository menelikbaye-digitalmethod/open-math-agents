import OMAStatements.S_mo_249723
import Mathlib
open MeasureTheory ProbabilityTheory
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_249723.main := by
  intro Ω m P inst n p hn hp X μ C hC hi h₂ hm hv ε hε
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let S (j : Fin p) : Ω → ℝ := ∑ i, fun ω => X i ω j
  have hS (j) : MemLp (S j) 2 P := by
    rw [show S j = (fun ω => ∑ i, X i ω j) by funext ω; simp [S]]
    exact memLp_finsetSum Finset.univ (fun i _ => h₂ i j)
  have hsm (j) : ∫ ω, S j ω ∂P = n * μ j := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (h₂ i j).integrable (by norm_num))]; simp [hm]
  have hsv (j) : Var[S j; P] ≤ n * C := by
    have hind := hi.comp (fun _ (x : Fin p → ℝ) => x j) (fun _ => measurable_pi_apply j)
    rw [show Var[S j; P] = _ from variance_sum (fun i => h₂ i j)]
    apply le_trans (Finset.sum_le_sum (g := fun _ => C) ?_)
    · simp
    intro i _
    rw [Finset.sum_eq_single i]; · simpa [covariance_self (h₂ i j).aestronglyMeasurable.aemeasurable] using hv i j
    · intro k _ hki; exact (hind.indepFun hki.symm).covariance_eq_zero (h₂ i j) (h₂ k j)
    · simp
  let D (j : Fin p) (ω : Ω) := (S j ω / n - μ j)^2
  have hDi (j) : Integrable (D j) P := by
    apply MemLp.integrable_sq
    simpa only [div_eq_mul_inv, Pi.sub_def] using ((hS j).mul_const (n:ℝ)⁻¹).sub (memLp_const (μ j))
  have hD (j) : ∫ ω, D j ω ∂P ≤ C / n := by
    have he (ω) : D j ω = (n:ℝ)⁻¹^2 * (S j ω - ∫ u, S j u ∂P)^2 := by
      rw [hsm]; dsimp [D]; field_simp
    simp only [he, integral_const_mul]
    rw [← variance_eq_integral (hS j).aestronglyMeasurable.aemeasurable]; calc
      _ ≤ (n:ℝ)⁻¹^2 * (n*C) := mul_le_mul_of_nonneg_left (hsv j) (sq_nonneg _)
      _ = _ := by field_simp
  have hiD : Integrable (fun ω => ∑ j, D j ω) P := integrable_finsetSum _ (fun j _ => hDi j)
  have H := mul_meas_ge_le_integral_of_nonneg (f := fun ω => ∑ j, D j ω) (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun j _ => sq_nonneg _) hiD ε
  rw [integral_finsetSum _ (fun j _ => hDi j)] at H
  have H' := H.trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hD j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H'
  simp only [D,S,Finset.sum_apply] at H'
  apply (le_div_iff₀ (mul_pos hn' hε)).2
  calc
    _ = n * (ε * P.real {ω | ε ≤ ∑ j, ((∑ i, X i ω j) / n - μ j)^2}) := by ring
    _ ≤ n * (p * (C/n)) := mul_le_mul_of_nonneg_left H' hn'.le
    _ = _ := by field_simp
