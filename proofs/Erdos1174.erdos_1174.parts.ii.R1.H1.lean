import OMAReductions.R_Erdos1174_erdos_1174_parts_ii_R1

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_ii_R1.H1 := by
  rintro ⟨V,E,irr,sym,count,mono⟩
  let G : SimpleGraph V := { Adj := E, symm := ⟨sym⟩, loopless := ⟨irr⟩ }
  refine ⟨V,G,?_,?_⟩
  · intro S h
    exact Cardinal.le_aleph0_iff_set_countable.mpr (count S fun x hx y hy hxy => h hx hy hxy)
  · intro col
    obtain ⟨f,hf,adj,k,hk⟩ := mono (fun x y => col s(x,y)) (fun _ _ => congrArg col Sym2.eq_swap)
    refine ⟨Set.range f,?_,Set.infinite_range_of_injective hf,k,?_⟩
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      exact adj i j (fun e => ne (congrArg f e))
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      exact hk i j (fun e => ne (congrArg f e))
