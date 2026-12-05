import OMAStatements.S_mo_510714

open CategoryTheory OMA.S_mo_510714

variable {C : Type*} [Category C] [Fintype C] [DecidableEq C]
  [∀ X Y : C, Fintype (X ⟶ Y)] [∀ X Y : C, DecidableEq (X ⟶ Y)]

theorem memWitnessSources (G : C) (p : ParallelPair C) :
    G ∈ witnessSources p ↔ ∃ h : G ⟶ p.1, h ≫ p.2.2.1 ≠ h ≫ p.2.2.2 := by
  unfold witnessSources
  constructor
  · intro h
    obtain ⟨⟨A, f⟩, hf, rfl⟩ := Finset.mem_image.mp h
    exact ⟨f, (Finset.mem_filter.mp hf).2⟩
  · rintro ⟨f, hf⟩
    exact Finset.mem_image.mpr ⟨⟨G, f⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩

theorem memWitnessTargets (G : C) (p : ParallelPair C) :
    G ∈ witnessTargets p ↔ ∃ h : p.2.1 ⟶ G, p.2.2.1 ≫ h ≠ p.2.2.2 ≫ h := by
  unfold witnessTargets
  constructor
  · intro h
    obtain ⟨⟨A, f⟩, hf, rfl⟩ := Finset.mem_image.mp h
    exact ⟨f, (Finset.mem_filter.mp hf).2⟩
  · rintro ⟨f, hf⟩
    exact Finset.mem_image.mpr ⟨⟨G, f⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_510714.main := by
  intro C _ _ _ _ _ G
  constructor
  · rw [generators, Finset.mem_inf, isSeparator_def]
    constructor
    · intro h X Y f g hfg
      by_contra hne
      let p : ParallelPair C := ⟨X, Y, f, g⟩
      obtain ⟨u, hu⟩ := (memWitnessSources G p).1 (h p (by simp [distinctPairs, p, hne]))
      exact hu (hfg u)
    · intro h p hp
      apply (memWitnessSources G p).2
      by_contra! hne
      exact (by simpa [distinctPairs] using hp : p.2.2.1 ≠ p.2.2.2) (h _ _ hne)
  · rw [cogenerators, Finset.mem_inf, isCoseparator_def]
    constructor
    · intro h X Y f g hfg
      by_contra hne
      let p : ParallelPair C := ⟨X, Y, f, g⟩
      obtain ⟨u, hu⟩ := (memWitnessTargets G p).1 (h p (by simp [distinctPairs, p, hne]))
      exact hu (hfg u)
    · intro h p hp
      apply (memWitnessTargets G p).2
      by_contra! hne
      exact (by simpa [distinctPairs] using hp : p.2.2.1 ≠ p.2.2.2) (h _ _ hne)
