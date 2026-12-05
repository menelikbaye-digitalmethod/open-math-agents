import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1

/-!
AI agents by Baris Ari

Enumerate the packing by an equivalence with a finite index type. Disjoint
edges determine the index from an endpoint, and looplessness distinguishes
the two endpoints of each edge.
-/

/-- Each endpoint of a disjoint oriented edge packing has a unique index and side. -/
theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  intro V M hloop hdisjoint
  classical
  let e := (Finset.equivFin M).symm
  let u : Fin M.card → V := fun i => (e i).val.1
  let v : Fin M.card → V := fun i => (e i).val.2
  refine ⟨u, v, ?_, fun i => (e i).property⟩
  rintro ⟨b, i⟩ ⟨c, j⟩ h
  change (if b then u i else v i) = (if c then u j else v j) at h
  have hindex : i = j := by
    by_contra hij
    have he := hdisjoint _ (e i).property _ (e j).property
      (fun eq => hij (e.injective (Subtype.ext eq)))
    have hmem (side : Bool) (k : Fin M.card) :
        (if side then u k else v k) ∈ ({u k, v k} : Set V) := by
      cases side <;> simp
    exact Set.disjoint_left.mp he (hmem b i) (h.symm ▸ hmem c j)
  subst j
  have hend : u i ≠ v i := hloop _ (e i).property
  cases b <;> cases c <;> simp_all
