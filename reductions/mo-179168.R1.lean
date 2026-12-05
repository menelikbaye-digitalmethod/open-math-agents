import OMAStatements.S_mo_179168

/-!
# Finite avoidance and compactness for the two-independent-sets problem

The finite problem asks about a functional on the span of the two finite
sets. Over a finite field the space of linear functions is a closed subset of
the compact product of copies of the field, giving the second step.
-/

namespace OMA.R_mo_179168_R1

/-- Hyperplane avoidance for two finite independent sets, in their finite-dimensional span. -/
def H1 : Prop := ∀ (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    (A B : Set V), Fintype.card K = 5 → A.Finite → B.Finite →
    LinearIndepOn K id A → LinearIndepOn K id B →
    ∃ f : Submodule.span K (A ∪ B) →ₗ[K] K,
      ∀ (x : V) (hx : x ∈ A ∪ B), f ⟨x, Submodule.subset_span hx⟩ ≠ 0

/-- Over a finite field, simultaneous avoidance can be tested on finite subfamilies. -/
def H2 : Prop := ∀ (K V ι : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    (v : ι → V), (∀ s : Finset ι, ∃ f : V →ₗ[K] K, ∀ i ∈ s, f (v i) ≠ 0) →
    ∃ f : V →ₗ[K] K, ∀ i, f (v i) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_179168.main := by
  classical
  intro finiteCase compactCase K _ _ V _ _ _ A B hK hA hB
  obtain ⟨g, hg⟩ := compactCase K V (A ∪ B : Set V) Subtype.val (by
    intro s
    let X : Finset V := s.image Subtype.val
    let A' := A ∩ (X : Set V)
    let B' := B ∩ (X : Set V)
    have ha : LinearIndepOn K id A := hA
    have hb : LinearIndepOn K id B := hB
    obtain ⟨f, hf⟩ := finiteCase K V A' B' hK
      (X.finite_toSet.subset Set.inter_subset_right)
      (X.finite_toSet.subset Set.inter_subset_right)
      (ha.mono Set.inter_subset_left) (hb.mono Set.inter_subset_left)
    obtain ⟨g, he⟩ := f.exists_extend
    refine ⟨g, fun i hi => ?_⟩
    have hx : i.val ∈ X := Finset.mem_image_of_mem _ hi
    have hm : i.val ∈ A' ∪ B' :=
      i.property.elim (fun h => Or.inl ⟨h,hx⟩) (fun h => Or.inr ⟨h,hx⟩)
    let w : Submodule.span K (A' ∪ B') := ⟨i, Submodule.subset_span hm⟩
    exact (LinearMap.congr_fun he w).symm ▸ hf i hm)
  by_cases h : (A ∪ B).Nonempty
  · obtain ⟨x,hx⟩ := h
    exact ⟨g, fun e => hg ⟨x,hx⟩ (by simp [e]), fun x hx => hg ⟨x,hx⟩⟩
  · obtain ⟨f,hf⟩ := exists_ne (0 : V →ₗ[K] K)
    exact ⟨f,hf,fun x hx => (h ⟨x,hx⟩).elim⟩

end OMA.R_mo_179168_R1
