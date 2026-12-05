import OMAStatements.S_mo_434476

open CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434476.main) := fun h => by
  let Z : MorphismProperty (Set Bool) := fun X Y _ => (false ∈ Y → false ∈ X) ∨ (true ∈ Y → true ∈ X)
  letI := h (Set Bool) Z ⟨fun _ => Or.inl id⟩
    ⟨fun {A A' B D f g _ _} sq hf => by
      have w1 : D ⊆ B ∪ A' := (sq.desc (homOfLE (X := Set Bool) Set.subset_union_left)
        (homOfLE (X := Set Bool) Set.subset_union_right) (Subsingleton.elim _ _)).le
      have w2 (i : Bool) (h : i ∈ A' → i ∈ A) (hi : i ∈ D) : i ∈ B := (w1 hi).elim id fun hi' => g.le (h hi')
      exact hf.elim (fun k => Or.inl (w2 false k)) fun k => Or.inr (w2 true k)⟩
    ⟨fun f _ _ h => h.elim (fun k => Or.inl fun x => f.le (k x)) fun k => Or.inr fun x => f.le (k x)⟩
  let o : Set Bool := ∅; let l : Set Bool := {false}; let r : Set Bool := {true}
  let e : o ⟶ o := 𝟙 _; let fl : o ⟶ l := homOfLE (Set.empty_subset _); let fr : o ⟶ r := homOfLE (Set.empty_subset _)
  let t : span e e ⟶ span fl fr := spanHomMk e fl fr (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hc := MorphismProperty.colimMap (W := Z) t (by
    rintro (_ | _ | _)
    · exact Or.inl id
    · exact Or.inr (by change true ∈ l → true ∈ o; simp [l, o])
    · exact Or.inl (by change false ∈ r → false ∈ o; simp [r, o]))
  change (false ∈ pushout fl fr → false ∈ pushout e e) ∨ (true ∈ pushout fl fr → true ∈ pushout e e) at hc
  rw [CompleteLattice.pushout_eq_sup l r o fl fr, CompleteLattice.pushout_eq_sup o o o e e] at hc
  simp [l, r, o] at hc
