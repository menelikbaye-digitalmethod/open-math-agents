import OMAStatements.S_mo_59075

theorem OMA.solution : type_of% @OMA.S_mo_59075.main := by
  dsimp only
  refine ⟨isClosed_singleton, fun hz => ?_⟩
  let ctblDepSpace : MeasurableSpace (ℝ → Set.Icc (0 : ℝ) 1) :=
    { MeasurableSet' := fun s =>
        ∃ C : Set ℝ, C.Countable ∧ ∀ x y : ℝ → Set.Icc (0 : ℝ) 1,
          (∀ r ∈ C, x r = y r) → (x ∈ s ↔ y ∈ s)
      measurableSet_empty := ⟨∅, Set.countable_empty, fun _ _ _ => Iff.rfl⟩
      measurableSet_compl := fun _ ⟨C, hC, h⟩ =>
        ⟨C, hC, fun x y hxy => (h x y hxy).not⟩
      measurableSet_iUnion := fun f hf => by
        choose C hC hfC using hf
        refine ⟨⋃ n, C n, Set.countable_iUnion hC, fun x y hxy => ?_⟩
        simp only [Set.mem_iUnion]
        exact exists_congr fun n => hfC n x y fun r hr => hxy r (Set.mem_iUnion_of_mem n hr) }
  have hle : (MeasurableSpace.pi : MeasurableSpace (ℝ → Set.Icc (0 : ℝ) 1)) ≤ ctblDepSpace := by
    refine iSup_le fun r s hs => ?_
    rcases hs with ⟨t, _, rfl⟩
    exact ⟨{r}, Set.countable_singleton r, fun x y hxy => by
      simp only [Set.mem_preimage]
      rw [hxy r (Set.mem_singleton r)]⟩
  obtain ⟨C, hC, hdep⟩ := hle _ hz
  have hr_ex : ∃ r : ℝ, r ∉ C := by
    by_contra h
    push Not at h
    have huniv : C = Set.univ := Set.eq_univ_iff_forall.mpr h
    rw [huniv] at hC
    exact not_countable (Set.countable_univ_iff.mp hC)
  obtain ⟨r, hr⟩ := hr_ex
  let z : ℝ → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, by norm_num⟩
  let y : ℝ → Set.Icc (0 : ℝ) 1 := Function.update z r ⟨1, by norm_num⟩
  have hzy : ∀ c ∈ C, y c = z c := fun c hc => by
    simp only [y]
    exact Function.update_of_ne (ne_of_mem_of_not_mem hc hr) _ z
  have hy_mem : y ∈ ({z} : Set (ℝ → Set.Icc (0 : ℝ) 1)) :=
    (hdep y z hzy).mpr (Set.mem_singleton z)
  have hy_eq : y r = z r := congrFun (Set.mem_singleton_iff.mp hy_mem) r
  have h10 : (1 : ℝ) = 0 := by
    have h := congrArg Subtype.val hy_eq
    simp [y, z] at h
  exact one_ne_zero h10
