import OMAStatements.S_mo_295140

open Set MeasureTheory TopologicalSpace OMA.S_mo_295140

theorem OMA.solution : type_of% @OMA.S_mo_295140.main := by
  letI : TopologicalSpace (Closeds ℝ) := fellTopology
  letI : MeasurableSpace (Closeds ℝ) := borel _
  letI : BorelSpace (Closeds ℝ) := ⟨rfl⟩
  let I (n : ℕ) := Set.Icc (-(n:ℝ)) (n:ℝ)
  let g (n : ℕ) (F : Closeds ℝ) := volume ((F : Set ℝ) ∩ I n)
  have mg (n : ℕ) : Measurable (g n) := by
    apply measurable_of_Iio
    intro c
    apply IsOpen.measurableSet
    rw [isOpen_iff_forall_mem_open]
    intro F hF
    obtain ⟨U,hsub,hopen,hvol⟩ := ((F : Set ℝ) ∩ I n).exists_isOpen_lt_of_lt c hF
    let K := I n \ U
    have hc : IsCompact K := isCompact_Icc.diff hopen
    let V := {G : Closeds ℝ | Disjoint (G : Set ℝ) K}
    refine ⟨V,?_,?_,?_⟩
    · intro G hG
      apply lt_of_le_of_lt (measure_mono ?_) hvol
      intro x hx
      by_contra hn
      exact Set.disjoint_left.mp hG hx.1 ⟨hx.2,hn⟩
    · exact TopologicalSpace.GenerateOpen.basic _ (Or.inr ⟨K,hc,rfl⟩)
    · exact Set.disjoint_left.mpr fun x hx hK => hK.2 (hsub ⟨hx,hK.1⟩)
  have hU (F : Closeds ℝ) : (⋃ n : ℕ, (F : Set ℝ) ∩ I n) = F := by
    ext x
    simp only [mem_iUnion,mem_inter_iff]
    constructor
    · rintro ⟨n,h,_⟩
      exact h
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_gt |x|
      exact ⟨n,h,by constructor <;> linarith [le_abs_self x,neg_le_abs x]⟩
  have mono (F : Closeds ℝ) : Monotone (fun n : ℕ => (F : Set ℝ) ∩ I n) := by
    intro i j hij x hx
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    exact ⟨hx.1,by dsimp [I] at hx ⊢; exact ⟨by linarith [hx.2.1],by linarith [hx.2.2]⟩⟩
  have eqv (F : Closeds ℝ) : volume (F : Set ℝ) = ⨆ n, g n F := by
    rw [← (mono F).measure_iUnion,hU]
  apply measurable_coe_ennreal_ereal.comp
  simpa only [eqv] using (Measurable.iSup mg)
