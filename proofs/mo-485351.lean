import OMAStatements.S_mo_485351

open OMA.S_mo_485351

theorem OMA.solution : type_of% @OMA.S_mo_485351.main := by
  intro m n w
  classical
  let limit (i : Fin m) := ∑ j, w i j
  let unpack (b : (i : Fin m) → Fin n → Fin (limit i + 1)) : Network m n :=
    fun i j => (b i j).val
  let allWeights := Finset.univ.image unpack
  let s := allWeights.filter (fun v => statistics v = statistics w)
  have hmem (v : Network m n) : v ∈ s ↔ statistics v = statistics w := by
    refine Finset.mem_filter.trans ⟨And.right, fun hv => ⟨?_, hv⟩⟩
    have hrow (i : Fin m) : ∑ j, v i j = limit i :=
      congrArg (fun q => (q.1 i).2) hv
    have hbound (i : Fin m) (j : Fin n) : v i j ≤ limit i := by
      rw [← hrow]
      exact Finset.single_le_sum (fun k _ => Nat.zero_le (v i k)) (Finset.mem_univ j)
    exact Finset.mem_image.mpr ⟨fun i j => ⟨v i j, Nat.lt_succ_of_le (hbound i j)⟩,
      Finset.mem_univ _, rfl⟩
  have hs : s.Nonempty := ⟨w, (hmem w).2 rfl⟩
  exact ⟨s, PMF.uniformOfFinset s hs, hmem,
    fun _ hv => PMF.uniformOfFinset_apply_of_mem hs hv,
    fun _ hv => PMF.uniformOfFinset_apply_of_notMem hs hv⟩
