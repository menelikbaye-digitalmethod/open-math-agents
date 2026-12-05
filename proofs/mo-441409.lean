import OMAStatements.S_mo_441409

/-! Independent pilot draws supply an upper confidence bound for the sum of second
moments. Apply Hoeffding to their centered squares, then use monotonicity of
Bernstein's expression in its variance argument. Credit: @hristovassilev. -/

open MeasureTheory ProbabilityTheory OMA.S_mo_441409
open scoped NNReal

private theorem bernstein_mono {K t u w : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hu : 0 ≤ u) (huw : u ≤ w) : bernsteinBound K t u ≤ bernsteinBound K t w := by
  unfold bernsteinBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hw : 0 ≤ w := hu.trans huw
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 ≤ t ^ 2 / 2 by positivity)) (sub_nonneg.mpr huw)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_441409.main := by
  intro Ω D _ _ μ _ ν _ n m K t η hm hK ht hη X Y hY hind hbound hmom
  dsimp only
  intro hBern
  let A := fun i : Fin n => ∫ ω, (X i ω) ^ 2 ∂μ
  let V := ∑ i, A i
  let Z := fun (j : Fin n × Fin m) (d : D) => A j.1 - (Y j d) ^ 2
  let c : ℝ≥0 := (‖K ^ 2‖₊ / 2) ^ 2
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i _ => integral_nonneg (fun ω => sq_nonneg _))
  have hZind : iIndepFun Z ν := hind.comp (fun j (r : ℝ) => A j.1 - r ^ 2)
    (fun j => measurable_const.sub (measurable_id.pow_const 2))
  have hZsub (j : Fin n × Fin m) : HasSubgaussianMGF (Z j) c ν := by
    have hI : ∀ᵐ d ∂ν, (Y j d)^2 ∈ Set.Icc 0 (K^2) := Filter.Eventually.of_forall fun d => by
      refine ⟨sq_nonneg _, ?_⟩
      have hab := (sq_le_sq₀ (abs_nonneg (Y j d)) hK.le).2 (hbound j d)
      simpa only [sq_abs] using hab
    have h := (hasSubgaussianMGF_of_mem_Icc ((hY j).pow_const 2).aemeasurable hI).neg
    simpa [Z, c, A, hmom j, Pi.neg_def, neg_sub] using h
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (s := Finset.univ) (c := fun _ => c) hZind (fun j _ => hZsub j)
    (mul_nonneg hm'.le hη.le)
  have hsum : (∑ j : Fin n × Fin m, A j.1) = (m : ℝ) * V := by
    rw [Fintype.sum_prod_type]
    simp [V, Finset.mul_sum]
  have hc : (c : ℝ) = (K ^ 2 / 2) ^ 2 := by
    simp [c, Real.norm_eq_abs]
  have hden : (2 : ℝ) * (↑(∑ _j : Fin n × Fin m, c) : ℝ) =
      2 * (n : ℝ) * (m : ℝ) * (K ^ 2 / 2) ^ 2 := by
    simp [hc, mul_assoc]
  rw [hden] at htail
  refine le_trans (measureReal_mono ?_) htail
  intro d hd
  change bernsteinBound K t (empirical Y d + η) < _ at hd
  have hlt : empirical Y d + η < V := by
    by_contra! hle
    exact (not_lt_of_ge (hBern.trans (bernstein_mono hK ht hV hle))) hd
  change (m : ℝ) * η ≤ ∑ j, (A j.1 - (Y j d)^2)
  rw [Finset.sum_sub_distrib, hsum]
  unfold empirical at hlt
  have hlt' : (∑ j, (Y j d) ^ 2) / (m : ℝ) < V - η := by linarith
  have h := (div_lt_iff₀ hm').1 hlt'
  linarith only [h]
