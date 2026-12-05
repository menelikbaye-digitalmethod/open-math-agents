import OMAStatements.S_mo_457167

namespace OMA.P_mo_457167

open OMA.S_mo_457167

/-- The constant function with value `a`. -/
noncomputable def cst (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : C(I01, I01) :=
  ContinuousMap.const I01 ⟨a, h0, h1⟩

/-- The asker's family `1, 2/10, 1/10`. -/
noncomputable def fam : Fin 3 → C(I01, I01) :=
  ![cst 1 (by norm_num) (by norm_num), cst (1 / 5) (by norm_num) (by norm_num),
    cst (1 / 10) (by norm_num) (by norm_num)]

lemma fam2 (x : I01) : (fam 2 x : ℝ) = 1 / 10 := rfl

lemma fam_val (i : Fin 3) (x : I01) : (fam i x : ℝ) = ![(1 : ℝ), 1 / 5, 1 / 10] i := by
  fin_cases i <;> rfl

theorem solution_main : ¬ StartingPoint := by
  intro h
  let p : I01 := ⟨0, le_refl _, zero_le_one⟩
  have inj : Function.Injective fam := by
    intro i j hij
    have := congrArg (fun g : C(I01, I01) => (g p : ℝ)) hij
    simp only [fam_val] at this
    fin_cases i <;> fin_cases j <;> simp_all
  have clos : ∀ i j, ∃ k, ∀ x, max (fam i x : ℝ) (fam j x) = fam k x := by
    intro i j
    by_cases hij : ![(1 : ℝ), 1 / 5, 1 / 10] j ≤ ![(1 : ℝ), 1 / 5, 1 / 10] i
    · exact ⟨i, fun x => by simp only [fam_val]; exact max_eq_left hij⟩
    · exact ⟨j, fun x => by simp only [fam_val]; exact max_eq_right (le_of_not_ge hij)⟩
  obtain ⟨x₀, hx⟩ := h 3 fam (by norm_num) inj clos
  have := hx 0 2
  simp only [Fin.sum_univ_three, fam2] at this
  norm_num [fam_val] at this

end OMA.P_mo_457167

theorem OMA.solution : type_of% @OMA.S_mo_457167.main := OMA.P_mo_457167.solution_main
