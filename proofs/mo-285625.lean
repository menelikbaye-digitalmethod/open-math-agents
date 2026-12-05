import OMAStatements.S_mo_285625

theorem OMA.solution : type_of% @OMA.S_mo_285625.main := by
  intro V _ C hC s hs
  have hbit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hequal : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  constructor
  · rintro ⟨hMissing, hProper⟩
    let z : V → ZMod 2 := fun i => if i ∈ s then 1 else 0
    refine ⟨z, ?_, ?_, ?_, fun hFull => (hMissing hFull).elim⟩
    · obtain ⟨i, hi⟩ := hs
      intro hz
      have h := congrFun hz i
      simp [z, hi] at h
    · intro i hi
      have his : i ∈ s := by
        by_contra h
        exact hi (by simp [z, h])
      exact ⟨his, hProper _ (Finset.erase_ssubset his)⟩
    · intro i hi j hj _
      simpa [z, hi, hj] using (show (1 : ZMod 2) + 1 = 0 by decide)
  · rintro ⟨z, hNonzero, hSupport, hCycle, hNotBoundary⟩
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hNonzero (funext h)
    have his := (hSupport i hi).1
    have hOne (j : V) (hjs : j ∈ s) : z j = 1 := by
      by_cases hji : j = i
      · simpa [hji] using hbit (z i) hi
      · exact (hequal (z j) (z i) (hCycle j hjs i his hji)).trans (hbit (z i) hi)
    have hz : z = fun j => if j ∈ s then 1 else 0 := by
      funext j
      by_cases hjs : j ∈ s
      · simpa [hjs] using hOne j hjs
      · have hj : z j = 0 := by
          by_contra h
          exact hjs ((hSupport j h).1)
        simp [hjs, hj]
    refine ⟨fun hFull => hNotBoundary hFull hz, ?_⟩
    intro t ht
    obtain ⟨j, hjs, hjt⟩ := Finset.not_subset.mp (not_le_of_gt ht)
    have hj0 : z j ≠ 0 := by rw [hOne j hjs]; decide
    exact hC ((hSupport j hj0).2) (Finset.subset_erase.mpr ⟨ht.le, hjt⟩)
