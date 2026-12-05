import OMAStatements.S_arxiv_2606_16810

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16810.main := by
  intro k A _ _ _ D σ hsimple hcomm
  let generators : Set A := Set.range (fun a : A => σ a - a)
  let I := Ideal.span generators
  have stable : ∀ a ∈ I, D a ∈ I := by
    intro a ha
    refine Submodule.span_induction (p := fun x _ => D x ∈ I) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, rfl⟩
      rw [map_sub, hcomm]
      exact Ideal.subset_span ⟨D x, rfl⟩
    · simpa only [map_zero] using I.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact I.add_mem hx hy
    · intro b x hx hDx
      change D (b * x) ∈ I
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x (D b)]
      exact I.add_mem (I.mul_mem_left b hDx) (I.mul_mem_left (D b) hx)
  rcases hsimple I stable with hzero | htop
  · left
    ext a
    apply sub_eq_zero.mp
    have ha : σ a - a ∈ I := Ideal.subset_span ⟨a, rfl⟩
    simpa [hzero] using ha
  · exact Or.inr htop
