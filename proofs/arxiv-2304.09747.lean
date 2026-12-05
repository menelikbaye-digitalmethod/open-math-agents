import OMAStatements.S_arxiv_2304_09747

open OMA.S_arxiv_2304_09747

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_09747.main := by
  intro Q _ S hS
  have heq : (S = {x | ∃ q ∈ S, ∃ σ ∈ Inn Q, σ q = x}) ↔ ∀ σ ∈ Inn Q, σ '' S = S :=
    ⟨fun h σ hσ => Set.Subset.antisymm
      (by rintro _ ⟨q, hq, rfl⟩; rw [h]; exact ⟨q, hq, σ, hσ, rfl⟩)
      fun x hx => ⟨σ⁻¹ x, by
        have hx' := hx; rw [h] at hx' ⊢
        obtain ⟨q, hq, τ, hτ, rfl⟩ := hx'
        exact ⟨q, hq, σ⁻¹ * τ, (Inn Q).mul_mem ((Inn Q).inv_mem hσ) hτ, rfl⟩, by simp⟩,
     fun h => Set.Subset.antisymm (fun x hx => ⟨x, hx, 1, (Inn Q).one_mem, rfl⟩)
      (by rintro _ ⟨q, hq, σ, hσ, rfl⟩; rw [← h σ hσ]; exact ⟨q, hq, rfl⟩)⟩
  refine ⟨Iff.trans ?_ heq.symm, heq⟩
  refine ⟨fun hc σ hσ => ?_, fun h x _ y hy => ?_⟩
  · induction hσ using Subgroup.closure_induction with
    | mem _ hx =>
      obtain ⟨z, rfl⟩ := hx
      refine Set.Subset.antisymm ?_ fun q hq => ⟨Rack.invAct z q, ?_, Rack.right_inv z q⟩
      · rintro _ ⟨q, hq, rfl⟩
        by_cases hz : z ∈ S
        · exact (hS z hz q hq).1
        · exact Classical.byContradiction fun h1 => (hc z hz _ h1).2 (by simpa using hq)
      · by_cases hz : z ∈ S
        · exact (hS z hz q hq).2
        · exact Classical.byContradiction fun h1 => (hc z hz _ h1).1 (by simpa using hq)
    | one => simp
    | mul _ _ _ _ hx hy => rw [Equiv.Perm.coe_mul, Set.image_comp, hy, hx]
    | inv σ _ hx => simpa using congrArg ((σ⁻¹ : Equiv.Perm Q) '' ·) hx.symm
  · have hm : Rack.act' x ∈ Inn Q := Subgroup.subset_closure ⟨x, rfl⟩
    refine ⟨fun h1 => hy ?_, fun h1 => hy ?_⟩
    · rw [← h _ hm] at h1
      obtain ⟨q, hq, h2⟩ := h1
      exact (Rack.act' x).injective h2 ▸ hq
    · rw [← h _ hm]; exact ⟨_, h1, Rack.right_inv x y⟩
