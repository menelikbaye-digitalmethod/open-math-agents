import OMAStatements.S_mo_27926
import Mathlib
open Set OMA.S_mo_27926

theorem OMA.solution : type_of% @OMA.S_mo_27926.main := by
  classical
  intro K M X I _ _ _ _ _ _ _ _ _ _ _ _ F hF
  constructor
  · intro h i
    have stable (g : M ≃ₐ[K] M) (a : M) (ha : a ∈ F i) : g a ∈ F i := by
      let A (j : I) : Set X := if j = i then univ else ∅
      have hc (j : I) : IsClosed (A j) := by by_cases hj : j = i <;> simp [A,hj]
      have hr : Restricted A F (fun _ : X => a) := by
        intro j x hx
        by_cases hj : j = i
        · simpa [hj] using ha
        · simp [A,hj] at hx
      exact (h A hc g _ continuous_const hr).2 i (Classical.arbitrary X) (by simp [A])
    apply IntermediateField.normal_iff_forall_map_eq.mpr
    intro s
    let g := AlgEquiv.ofBijective s (Algebra.IsAlgebraic.algHom_bijective s)
    ext a
    rw [IntermediateField.mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact stable g b hb
    · intro ha
      exact ⟨g.symm a, stable g.symm a ha, g.apply_symm_apply a⟩
  · intro hn A _ g f hf hr
    refine ⟨continuous_of_discreteTopology.comp hf, ?_⟩
    intro i x hx
    have he := IntermediateField.normal_iff_forall_map_eq.mp (hn i) g.toAlgHom
    rw [← he]
    exact ((F i).map_mem_map g.toAlgHom).mpr (hr i x hx)
