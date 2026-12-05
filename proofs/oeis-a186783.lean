import OMAStatements.S_oeis_a186783

open OMA.S_oeis_a186783 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a186783.main) := by
  intro h
  obtain ⟨g,_,e⟩ := Finset.exists_mem_eq_sup (f := len)
    (s := (Finset.univ : Finset (Equiv.Perm (Fin 5)))) ⟨1,by simp⟩
  have t := ((h.2.2.2.2 5 (by decide) g).mp e.symm) 2
  exact (g 2).isLt.not_ge (by simpa using t.ge)
