import OMAStatements.S_mo_364714

open OMA.S_mo_364714
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  let f : Fin 3 → Module.Dual ℝ Vec := fun i =>
    { toFun := fun x => dotProduct (e i) x
      map_add' := by intro x y; simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c x; simp [dotProduct, Finset.mul_sum, mul_left_comm ] }
  obtain ⟨w, hw⟩ : ∃ w : Vec, ∀ i, dotProduct (e i) w ≠ 0 := by
    obtain ⟨w, hw⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f (by
      intro i
      refine ⟨e i, ?_⟩
      change dotProduct (e i) (e i) ≠ 0
      rw [he i]
      norm_num)
    exact ⟨w, hw⟩
  have hw0 : w ≠ 0 := by
    intro h
    have := hw 0
    simp [h, dotProduct] at this
  have hpos : 0 < dotProduct w w := by
    have hn : 0 ≤ dotProduct w w := by
      exact Finset.sum_nonneg (fun i hi => mul_self_nonneg (w i))
    have hne : dotProduct w w ≠ 0 := by simpa using hw0
    exact lt_of_le_of_ne hn (Ne.symm hne)
  let c := (Real.sqrt (dotProduct w w))⁻¹
  let u : Vec := c • w
  have hsqrt : Real.sqrt (dotProduct w w) ^ 2 = dotProduct w w := Real.sq_sqrt hpos.le
  have hspos : 0 < Real.sqrt (dotProduct w w) := Real.sqrt_pos.2 hpos
  have hu : dotProduct u u = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul, c]
    field_simp
    nlinarith
  have hne : ∀ i, dotProduct (e i) u ≠ 0 := by
    intro i
    simp only [u, dotProduct_smul, smul_eq_mul, c]
    exact mul_ne_zero (inv_ne_zero (ne_of_gt hspos)) (hw i)
  refine ⟨0, (0,u,0), (0,-u,0), ?_, ?_, ?_⟩
  · intro h
    have : u = -u := by simpa using congrArg (fun z : ℝ × Vec × Vec => z.2.1) h
    have : u = 0 := by ext i; have hh := congrFun this i; simp only [Pi.neg_apply, Pi.zero_apply] at *; linarith
    simp [this, dotProduct] at hu
  · simp [IsSolution, hu, hne]
  · simp [IsSolution, hu, hne]
