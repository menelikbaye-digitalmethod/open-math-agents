import OMAStatements.S_mo_360365

open Matrix OMA.S_mo_360365

theorem laplaceWeighted {n : ℕ} {S : Type*} [Fintype S] (A : S → Mat n) (w : S → ℝ) :
    (∑ s, w s • laplace (A s)) = laplace (∑ s, w s • A s) := by
  ext i j
  simp only [Matrix.sum_apply, laplace, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    mul_sub, Finset.sum_sub_distrib]
  congr 1
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Finset.mul_sum]
    exact Finset.sum_comm
  · simp [Matrix.diagonal_apply_ne _ h]

theorem expectedLaplace (n : ℕ) (S : Type*) [Fintype S] (A : S → Mat n)
    (w : S → ℝ) (p : ℝ) (h : ∀ i j, (∑ s, w s * A s i j) = if i = j then 0 else p) :
    (∑ s, w s • laplace (A s)) = p • ((n : ℝ) • (1 : Mat n) - ones n) := by
  let J : Mat n := ones n
  have hA : (∑ s, w s • A s) = p • (J - 1) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, J, ones]
  rw [laplaceWeighted, hA]
  have hrow (i : Fin n) : (∑ j : Fin n, (p • (J - 1)) i j) = p * ((n : ℝ) - 1) := by
    simp [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Matrix.one_apply, J, ones]
  ext i j
  by_cases hij : i = j
  · subst j
    rw [laplace, Matrix.sub_apply, Matrix.diagonal_apply_eq, hrow i]
    simp [Matrix.one_apply, J, ones, Matrix.smul_apply]
  · simp [laplace, Matrix.one_apply, Matrix.diagonal_apply_ne _ hij, hij, J, ones,
      Matrix.smul_apply]

def lapThree (e : Edges) : Mat 3 :=
  let a := edge e.1
  let b := edge e.2.1
  let c := edge e.2.2
  !![a + b, -a, -b; -a, a + c, -c; -b, -c, b + c]

theorem lapThree_eq (e : Edges) : laplace (adjThree e) = lapThree e := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplace, adjThree, lapThree, Fin.sum_univ_three] <;> ring

theorem entryTwo {R : Type*} (a b c : R) : ![a, b, c] (2 : Fin 3) = c := rfl

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_360365.main := by
  refine ⟨expectedLaplace, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ t
    rw [lapThree_eq]
    cases a <;> cases b <;> cases c <;>
      simp only [lapThree, Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, Matrix.of_apply, entryTwo, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      norm_num [middle, largest, count, edge, Fin.ext_iff] <;> ring
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · simp [Fintype.sum_prod_type, middle, count, weight]
      ring
    · simp [Fintype.sum_prod_type, largest, count, weight]
      ring
    · intro t
      have hm : (∑ e : Edges, weight p e • laplace (adjThree e)) =
          p • !![2, -1, -1; -1, 2, -1; -1, -1, 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Fintype.sum_prod_type, laplace, adjThree, edge, weight,
            Fin.sum_univ_three] <;> ring
      rw [hm]
      simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Matrix.of_apply, entryTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num [Fin.ext_iff]
      ring
