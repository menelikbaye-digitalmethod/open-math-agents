import OMAStatements.S_mo_406679
open Set
theorem OMA.solution : type_of% @OMA.S_mo_406679.main := by
  classical
  intro G _ I hI hf
  have hex (g : G) : ∃ z, (g,z) ∈ I := by
    have H := hf.preimage (f := fun z : ℕ => (g,z)) (fun _ _ _ _ e => congrArg Prod.snd e)
    obtain ⟨z,hz⟩ := H.exists_notMem
    exact ⟨z, by simpa using hz⟩
  let h (g : G) := Nat.find (hex g)
  have spec (g : G) : (g,h g) ∈ I := Nat.find_spec (hex g)
  have eqv (g : G) (z : ℕ) : (g,z) ∈ I ↔ h g ≤ z :=
    ⟨fun hz => Nat.find_min' (hex g) hz, fun hz => hI (show (g,h g) ≤ (g,z) from ⟨le_rfl,hz⟩) (spec g)⟩
  refine ⟨h, ⟨?_,eqv,?_,?_⟩, ?_⟩
  · intro a b hab
    exact (eqv b (h a)).mp (hI (show (a,h a) ≤ (b,h a) from ⟨hab,le_rfl⟩) (spec a))
  · apply (hf.image Prod.fst).subset
    intro g hg
    refine ⟨(g,0),?_,rfl⟩
    change (g,0) ∉ I
    simpa [eqv] using hg
  · refine ⟨{ toFun := fun x => ⟨x.val.1, x.val.2,
                  lt_of_not_ge (fun hh => x.property ((eqv _ _).mpr hh))⟩
              invFun := fun x => ⟨(x.1,x.2.val),fun hh => (Nat.not_lt_of_ge ((eqv _ _).mp hh)) x.2.isLt⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }⟩
  · intro p hp
    funext g
    apply le_antisymm
    · exact (hp.2.1 g _).mp (spec g)
    · exact (eqv g _).mp ((hp.2.1 g _).mpr le_rfl)
