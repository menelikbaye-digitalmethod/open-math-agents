import OMAStatements.S_mo_137320

namespace OMA.S_mo_137320

open MvPolynomial

private def center {n : ℕ} (i : Fin n) : ℝ := 3 * (i.val : ℝ) + 2

private noncomputable def quadratic (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  (∑ i : Fin n, (X i ^ 2 - C (2 * center i) * X i + C (center i ^ 2))) - C 1

private theorem eval_quadratic {n : ℕ} (x : Fin n → ℝ) :
    eval x (quadratic n) = (∑ i, (x i - center i) ^ 2) - 1 := by
  simp only [quadratic, map_sub, map_sum, map_add, map_mul, map_pow, eval_X, eval_C]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem degree_quadratic {n : ℕ} (j : Fin n) : (quadratic n).totalDegree = 2 := by
  classical
  apply le_antisymm
  · apply (totalDegree_sub_C_le _ _).trans
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · simp
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; decide)
    · rw [totalDegree_C]
      decide
  · have hc : (quadratic n).coeff (Finsupp.single j 2) = 1 := by
      simp only [quadratic, coeff_sub, coeff_sum, coeff_add, coeff_single_X_pow,
        coeff_C_mul, coeff_single_X, coeff_C]
      simp [eq_comm]
    have hs : Finsupp.single j 2 ∈ (quadratic n).support :=
      mem_support_iff.mpr (by rw [hc]; norm_num)
    simpa using le_totalDegree hs

private theorem strictMono_of_negative {n : ℕ} {x : Fin n → ℝ}
    (hx : eval x (quadratic n) < 0) : StrictMono x := by
  rw [eval_quadratic] at hx
  have close (i : Fin n) : (x i - center i) ^ 2 < 1 := by
    have h := Finset.single_le_sum (f := fun j : Fin n => (x j - center j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  intro i j hij
  have hnat : i.val + 1 ≤ j.val := hij
  have hsep : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hnat
  have hgap : center i + 3 ≤ center j := by dsimp [center]; linarith
  nlinarith [close i, close j, sq_nonneg (x i - center i - 1),
    sq_nonneg (x j - center j + 1)]

private theorem at_center (n : ℕ) : eval center (quadratic n) < 0 := by
  simp [eval_quadratic]

private theorem nonsymmetric {n : ℕ} (hn : 2 ≤ n) : ¬ (quadratic n).IsSymmetric := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i < j := by change 0 < 1; decide
  intro h
  have hneg : eval (center ∘ Equiv.swap i j) (quadratic n) < 0 := by
    rw [← eval_rename, h (Equiv.swap i j)]
    exact at_center n
  have hrev := strictMono_of_negative hneg hij
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hrev
  norm_num [i, j, center] at hrev

end OMA.S_mo_137320

open OMA.S_mo_137320 in
theorem OMA.solution : type_of% @OMA.S_mo_137320.main := by
  intro n hn
  refine ⟨quadratic n, degree_quadratic ⟨0, by omega⟩, nonsymmetric hn, ?_, ?_⟩
  · intro x _ hcard
    by_contra! hneg
    rw [Finset.card_image_of_injective _ (strictMono_of_negative hneg).injective,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact (lt_irrefl n) hcard
  · exact ⟨center, fun i => by dsimp [center]; positivity, at_center n⟩
