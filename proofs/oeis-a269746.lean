import OMAStatements.S_oeis_a269746

open OMA.S_oeis_a269746

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269746.main) := by
  intro h
  have hiff := h 2 (by decide) {1, 3}
  have htri : IsOptTri 2 {1, 3} := by
    refine ⟨by decide, ?_, ?_⟩
    · intro r c d hd hlt
      have : r = 0 ∧ c = 0 ∧ d = 1 := by omega
      rcases this with ⟨rfl, rfl, rfl⟩
      decide
    · intro T hT hno
      have hmem : T ∈ (Finset.Icc 1 3).powerset := Finset.mem_powerset.mpr hT
      have hno' : ¬ (diagIdx 2 0 0 ∈ T ∧ diagIdx 2 (0 + 1) 0 ∈ T ∧ diagIdx 2 0 (0 + 1) ∈ T) :=
        hno 0 0 1 (by decide) (by decide)
      have hbound : ∀ U ∈ (Finset.Icc 1 3).powerset,
          ¬ (diagIdx 2 0 0 ∈ U ∧ diagIdx 2 (0 + 1) 0 ∈ U ∧ diagIdx 2 0 (0 + 1) ∈ U) →
          triOnes 2 U ≤ triOnes 2 {1, 3} := by
        decide
      exact hbound T hmem hno'
  have hsq : IsOptSq 2 {1, 3} := hiff.mp htri
  have hle : sqOnes 2 {1, 2} ≤ sqOnes 2 {1, 3} := by
    refine hsq.2.2 {1, 2} (by decide) ?_
    intro r c d hd hr hc
    have : r = 0 ∧ c = 0 ∧ d = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩
    decide
  have hlt : sqOnes 2 {1, 3} < sqOnes 2 {1, 2} := by decide
  omega
