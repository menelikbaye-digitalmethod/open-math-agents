import OMAStatements.S_mo_438543

open Matrix
open scoped Matrix


theorem OMA.solution : type_of% @OMA.S_mo_438543.main := by
  intro m U V W dG dH dX _ _ _ X E hE e candidates
  have hspan : ⊤ ≤ Submodule.span ℝ candidates := by
    rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hplus : e i + E *ᵥ e i ∈ Submodule.span ℝ candidates :=
      Submodule.subset_span (Or.inl (Set.mem_range_self i))
    have hminus : e i - E *ᵥ e i ∈ Submodule.span ℝ candidates :=
      Submodule.subset_span (Or.inr (Set.mem_range_self i))
    have h := (Submodule.span ℝ candidates).smul_mem (1 / 2 : ℝ)
      ((Submodule.span ℝ candidates).add_mem hplus hminus)
    have he : (1 / 2 : ℝ) • (e i + E *ᵥ e i + (e i - E *ᵥ e i)) = e i := by
      module
    rwa [he] at h
  let b := Module.Basis.ofSpan hspan
  refine ⟨_, b, Module.Basis.ofSpan_subset hspan, ?_⟩
  intro i
  have hi := Module.Basis.ofSpan_subset hspan (Set.mem_range_self i)
  change b i ∈ candidates at hi
  rcases hi with ⟨j, hj⟩ | ⟨j, hj⟩
  · left
    rw [← hj, Matrix.mulVec_add, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec, add_comm]
  · right
    rw [← hj, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec, neg_sub]
