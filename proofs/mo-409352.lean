import OMAStatements.S_mo_409352

open OMA.S_mo_409352 in
/-- Counterexample: the punctured line `{0}ᶜ` in dimension one. Inflating it by any `r > 0`
gives the whole line, and eroding the whole line gives the whole line again, not `{0}ᶜ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_409352.main := by
  refine ⟨1, ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))), isOpen_compl_singleton, ?_⟩
  rintro ⟨r, hr, h1, -⟩
  have hne : EuclideanSpace.single (0 : Fin 1) r ≠ 0 := by
    intro h
    have h2 := congrArg (fun v => ‖v‖) h
    simp [EuclideanSpace.norm_single] at h2
    exact hr.ne' h2
  have hinf : inflate r ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = Set.univ := by
    ext x
    simp only [inflate, Set.mem_iUnion₂, Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · subst hx
      refine ⟨EuclideanSpace.single (0 : Fin 1) r, hne, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_left, EuclideanSpace.norm_single, Real.norm_eq_abs,
        abs_of_pos hr]
    · exact ⟨x, hx, Metric.mem_closedBall_self hr.le⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      erode r (inflate r ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) := by
    rw [hinf]
    simp [erode]
  rw [h1] at h0
  exact h0 rfl
