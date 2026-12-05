import OMAStatements.S_mo_226457

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_226457.main := by
  intro R _ f
  constructor
  · intro M
    constructor
    · rintro ⟨hM, hf⟩
      letI := Ideal.Quotient.field M
      let π := Ideal.Quotient.mk M
      have hπ : eval₂RingHom (π.comp C) (π X) = π := by
        ext <;> simp [π]
      refine ⟨R[X] ⧸ M, inferInstance, π.comp C, π X, ?_⟩
      rw [hπ]
      exact ⟨Ideal.Quotient.mk_surjective, Ideal.Quotient.eq_zero_iff_mem.mpr hf,
        Ideal.mk_ker.symm⟩
    · rintro ⟨K, _, ι, x, hs, hf, rfl⟩
      exact ⟨RingHom.ker_isMaximal_of_surjective _ hs, hf⟩
  · intro g
    let J : Ideal R[X] := Ideal.span {f}
    have hj : g ∈ J.jacobson ↔ ∀ M : Ideal R[X], M.IsMaximal → f ∈ M → g ∈ M := by
      simp only [J, Ideal.jacobson, Ideal.mem_sInf, Set.mem_setOf_eq,
        Ideal.span_singleton_le_iff_mem]
      constructor
      · intro h M hm hf
        exact h ⟨hf, hm⟩
      · intro h M hm
        exact h M hm.2 hm.1
    rw [← hj, Ideal.mem_jacobson_iff]
    simp only [J, Ideal.mem_span_singleton, mul_add, mul_one, mul_assoc, add_comm]
