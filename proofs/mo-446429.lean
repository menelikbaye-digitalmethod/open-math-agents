import OMAStatements.S_mo_446429

open Finset Geometry Set

private theorem cone {V : Type} [DecidableEq V] (K A : PreAbstractSimplicialComplex V)
    (hle : A ≤ K)
    (he : ∀ s ∈ K, s ∉ A → ∀ v : V, ({v} : Finset V) ∈ A → insert v s ∈ K) :
    K = A ∨ ∀ v : V, ({v} : Finset V) ∈ A → ∀ s ∈ K, insert v s ∈ K := by
  classical
  by_cases hk : K = A
  · exact Or.inl hk
  right
  have ht : ∃ t, t ∈ K ∧ t ∉ A := by
    by_contra! h
    exact hk (le_antisymm h hle)
  obtain ⟨t, htK, htA⟩ := ht
  have extend : ∀ u : Finset V, (∀ w ∈ u, ({w} : Finset V) ∈ A) → t ∪ u ∈ K := by
    intro u
    induction u using Finset.induction_on with
    | empty => simpa using fun _ : (∀ w ∈ (∅ : Finset V), ({w} : Finset V) ∈ A) => htK
    | @insert w u hw ih =>
      intro hu
      have htu := ih (fun z hz => hu z (mem_insert_of_mem hz))
      have hn : t ∪ u ∉ A := fun ha => htA
        (A.isRelLowerSet_faces ha |>.2 subset_union_left (K.isRelLowerSet_faces htK).1)
      have hEq : t ∪ insert w u = insert w (t ∪ u) := Finset.union_insert ..
      rw [hEq]
      exact he (t ∪ u) htu hn w (hu w (mem_insert_self _ _))
  intro v hv s hs
  by_cases ha : s ∈ A
  · have hU : t ∪ insert v s ∈ K := extend _ (by
      intro w hw
      rcases mem_insert.mp hw with rfl | hws
      · exact hv
      · exact (A.isRelLowerSet_faces ha).2 (singleton_subset_iff.mpr hws) (singleton_nonempty _))
    exact (K.isRelLowerSet_faces hU).2 subset_union_right (insert_nonempty _ _)
  · exact he s hs ha v hv

theorem OMA.solution : type_of% @OMA.S_mo_446429.main := by
  constructor
  · intro V _ K A hA he
    exact cone K A hA he
  · intro E _ _ _ _ _ _ K A hA he hc
    have hcone := cone K.toPreAbstractSimplicialComplex A.toPreAbstractSimplicialComplex hA he
    rcases hcone with h | h
    · have hKA : K = A := by
        apply Geometry.SimplicialComplex.ext
        exact congrArg PreAbstractSimplicialComplex.faces h
      rwa [hKA]
    · letI := hc
      obtain ⟨x⟩ := (inferInstance : Nonempty A.space)
      obtain ⟨s, hs, _⟩ := A.mem_space_iff.mp x.property
      obtain ⟨v, hv⟩ := A.nonempty_of_mem_faces hs
      have hva : v ∈ A.vertices := A.down_closed hs (singleton_subset_iff.mpr hv) (singleton_nonempty _)
      have hvk : v ∈ K.vertices := hA hva
      have star : StarConvex ℝ v K.space := by
        intro p hp a b ha hb hab
        obtain ⟨u, hu, hpu⟩ := K.mem_space_iff.mp hp
        have hface : insert v u ∈ K.faces := h v hva u hu
        have h1 : v ∈ convexHull ℝ (↑(insert v u) : Set E) := subset_convexHull ℝ _ (by simp)
        have h2 : p ∈ convexHull ℝ (↑(insert v u) : Set E) :=
          convexHull_mono (by simp) hpu
        exact K.convexHull_subset_space hface ((convex_convexHull ℝ _).starConvex h1 h2 ha hb hab)
      exact star.contractibleSpace ⟨v, K.vertices_subset_space hvk⟩
