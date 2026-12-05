import OMAStatements.S_arxiv_2611_29786

open OMA.S_arxiv_2611_29786

/-!
The union in TSet is Mathlib's greatest fixed point. For a vertex in Q,
membership in the kernel is equivalent to having no successor in the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29786.main := by
  intro V E c hc
  have key (Q : Set V) : IsKernel E Q (kappa E c Q) := by
    let f : Set V →o Set V := ⟨Phi E c Q, by
      intro A B hab x ⟨hx, hcx, h⟩
      refine ⟨hx, hcx, fun y hy hxy => ?_⟩
      obtain ⟨z, hz, hyz⟩ := h y hy hxy
      exact ⟨z, hab hz, hyz⟩⟩
    have ht : TSet E c Q = f.gfp := by
      change sSup {S : Set V | S ⊆ {x | x ∈ Q ∧ c x = false} ∧ S ⊆ Phi E c Q S} =
        sSup {S : Set V | S ⊆ Phi E c Q S}
      congr 1
      ext S
      exact ⟨And.right, fun h => ⟨fun _ hx => ⟨(h hx).1, (h hx).2.1⟩, h⟩⟩
    have hfix : Phi E c Q f.gfp = f.gfp := f.map_gfp
    have hT (x : V) : x ∈ f.gfp ↔
        x ∈ Q ∧ c x = false ∧ ∀ y ∈ Q, E x y → ∃ z ∈ f.gfp, E y z :=
      Iff.of_eq (congrArg (fun S : Set V => x ∈ S) hfix.symm)
    have hK (x : V) : x ∈ kappa E c Q ↔
        x ∈ f.gfp ∨ x ∈ Q ∧ c x = true ∧ ∀ y ∈ f.gfp, ¬ E x y := by
      simp only [kappa, ht, Set.mem_union, Set.mem_ofPred_eq]
    have edge (x y : V) (h : E x y) : c x = false ↔ c y = true := by
      have hn := hc x y h
      cases hx : c x <;> cases hy : c y <;> simp [hx, hy] at hn ⊢
    have hK' (x : V) : x ∈ kappa E c Q ↔
        x ∈ Q ∧ ¬ ∃ y ∈ kappa E c Q, E x y := by
      cases h : c x <;> grind
    unfold IsKernel
    grind
  exact ⟨key, fun Q => ⟨_, key Q⟩⟩
