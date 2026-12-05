import OMAStatements.S_mo_405305
import Mathlib

open Set MeasurableSpace in
theorem OMA.solution : type_of% @OMA.S_mo_405305.main := by
  intro Ω _ P hne hdisj hcov
  have blocks : ∀ S, (DynkinSystem.generate P).Has S → ∀ B ∈ P, (B ∩ S).Nonempty → B ⊆ S := by
    intro S hS
    change DynkinSystem.GenerateHas P S at hS
    induction hS with
    | basic t ht =>
      intro B hB hBt
      by_cases e : B = t
      · exact e ▸ subset_rfl
      · exact absurd hBt (Set.not_nonempty_iff_eq_empty.mpr
          (Set.disjoint_iff_inter_eq_empty.mp (hdisj hB ht e)))
    | empty => intro B _ h; simp at h
    | compl _ ih =>
      intro B hB ⟨x, hxB, hxa⟩ y hyB hya
      have := ih B hB ⟨y, hyB, hya⟩
      exact hxa (this hxB)
    | iUnion _ _ ih =>
      intro B hB ⟨x, hxB, hx⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact (ih i B hB ⟨x, hxB, hi⟩).trans (Set.subset_iUnion _ i)
  have cover : ∀ x : Ω, ∃ B ∈ P, x ∈ B := by
    intro x
    have : x ∈ ⋃₀ P := hcov ▸ Set.mem_univ x
    simpa using this
  ext S
  constructor
  · rintro ⟨hS, ⟨x, hx⟩, hmin⟩
    obtain ⟨B, hB, hxB⟩ := cover x
    have hBS := blocks S hS B hB ⟨x, hxB, hx⟩
    have := hmin B (DynkinSystem.GenerateHas.basic B hB) (hne B hB) hBS
    exact this ▸ hB
  · intro hS
    refine ⟨DynkinSystem.GenerateHas.basic S hS, hne S hS, fun T hT ⟨x, hx⟩ hTS => ?_⟩
    exact Set.Subset.antisymm hTS (blocks T hT S hS ⟨x, hTS hx, hx⟩)
