import OMAStatements.S_mo_392570

open OMA.S_mo_392570

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392570.main) := by
  intro claim
  let X := ULift Bool
  let Y := ULift Unit
  letI : TopologicalSpace X := ⊤
  let f : X → Y := fun _ => ⟨()⟩
  have hf : Continuous f := continuous_const
  have h : lifts f := by
    letI : TopologicalSpace (Fin 5) := upTopology leftRel
    letI : TopologicalSpace (Fin 3) := upTopology rightRel
    intro u v hu hv hsq
    let star (i : Fin 5) := {j | i = j ∨ leftRel i j}
    have hs (i : Fin 5) : IsOpen (star i) := by
      change ∀ x : Fin 5, i = x ∨ leftRel i x → ∀ y, leftRel x y → i = y ∨ leftRel i y
      unfold leftRel; fin_cases i <;> decide
    have hmem (w z : X) : u z ∈ star (u w) := by
      have hopen := hu.isOpen_preimage _ (hs (u w))
      rcases ((TopologicalSpace.isOpen_top_iff _).mp hopen) with he | he
      · have hw : w ∈ u ⁻¹' star (u w) := Or.inl rfl
        rw [he] at hw
        exact hw.elim
      · change z ∈ u ⁻¹' star (u w)
        rw [he]
        trivial
    have heq (z : X) : u ⟨false⟩ = u z := by
      rcases hmem ⟨false⟩ z with hz | hz
      · exact hz
      rcases hmem z ⟨false⟩ with hz' | hz'
      · exact hz'.symm
      have asymm : ∀ i j : Fin 5, leftRel i j → ¬ leftRel j i := by unfold leftRel; decide
      exact (asymm _ _ hz hz').elim
    refine ⟨fun _ => u ⟨false⟩, continuous_const, funext heq, ?_⟩
    funext y
    obtain ⟨⟨⟩⟩ := y
    exact congrFun hsq ⟨false⟩
  have he := ((claim X Y f hf).mpr h).1.injective
  exact Bool.false_ne_true (congrArg ULift.down (he (show f ⟨false⟩ = f ⟨true⟩ from rfl)))
