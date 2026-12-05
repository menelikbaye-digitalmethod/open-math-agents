import OMAStatements.S_mo_19184

open scoped NNReal
open OMA.S_mo_19184 ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_19184.main := by
  intro n k d hk w
  let v (i : Fin n) : ℝ≥0 := if w i = 0 then 1 else (w i)⁻¹
  have hv (i) : 0 < v i := by
    dsimp [v]
    split_ifs with h
    · norm_num
    · exact inv_pos.mpr (pos_iff_ne_zero.mpr h)
  let s := Finset.univ.filter (fun i => w i ≠ 0)
  let a (i : Fin n) : ℝ := (Real.sqrt (2 * Real.pi * (v i : ℝ)))⁻¹
  have ha (i) : 0 < a i := by
    have := (NNReal.coe_pos.mpr (hv i))
    dsimp [a]
    positivity
  refine ⟨v, hv, ∏ i ∈ s, (1 / (k : ℝ)) * (a i) ^ d, ?_, ?_⟩
  · exact Finset.prod_pos (fun i _ => mul_pos (by positivity) (pow_pos (ha i) d))
  intro x c z
  let u (i : Fin n) := (w i : ℝ) * ∑ j, (x i j - c (z i) j)^2
  have factor (i) (hi : i ∈ s) :
      (∏ j, gaussianPDFReal (c (z i) j) (v i) (x i j)) =
        a i ^ d * Real.exp (-u i / 2) := by
    have hw : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    simp only [gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 1
    congr 1
    simp only [v, if_neg hw, NNReal.coe_inv, u]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    have hw' : (w i : ℝ) ≠ 0 := by exact_mod_cast hw
    field_simp
  change (∏ i ∈ s, (1 / (k : ℝ)) * _) = _
  calc
    _ = ∏ i ∈ s, ((1 / (k : ℝ)) * a i ^ d) * Real.exp (-u i / 2) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [factor i hi, mul_assoc]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 1
      congr 1
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
      have hsum : ∑ i ∈ s, u i = cost w x c z := by
        unfold cost
        dsimp [s, u]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : w i = 0 <;> simp [h]
      rw [hsum]
