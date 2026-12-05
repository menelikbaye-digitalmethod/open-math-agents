import OMAStatements.S_mo_413681

open Set

namespace OMA.S_mo_413681

private theorem exists_open_meagre_set {Y : Type*} [TopologicalSpace Y] (h : ¬ BaireSpace Y) :
    ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ IsMeagre U := by
  have failure : ¬ ∀ f : ℕ → Set Y, (∀ n, IsOpen (f n)) → (∀ n, Dense (f n)) →
      Dense (⋂ n, f n) := fun hBaire ↦ h ⟨hBaire⟩
  push Not at failure
  obtain ⟨f, hOpen, hDense, hFailure⟩ := failure
  let G : Set Y := ⋂ n, f n
  have hMeagre : IsMeagre Gᶜ := by
    rw [IsMeagre, compl_compl]
    exact countable_iInter_mem.mpr fun n ↦ residual_of_dense_open (hOpen n) (hDense n)
  obtain ⟨y, hy⟩ : ∃ y, y ∉ closure G := not_forall.mp hFailure
  exact ⟨(closure G)ᶜ, isClosed_closure.isOpen_compl, ⟨y, hy⟩,
    IsMeagre.mono (compl_subset_compl.mpr subset_closure) hMeagre⟩

private theorem countable_power_meagre {Y : Type*} [TopologicalSpace Y]
    {U : Set Y} (hOpen : IsOpen U) (hNonempty : U.Nonempty) (hMeagre : IsMeagre U) :
    IsMeagre (univ : Set (ℕ → Y)) := by
  classical
  let V : Set (ℕ → Y) := ⋃ n : ℕ, Function.eval n ⁻¹' U
  have hVOpen : IsOpen V := isOpen_iUnion fun n ↦ hOpen.preimage (continuous_apply n)
  have hVMeagre : IsMeagre V := isMeagre_iUnion fun n ↦
    IsMeagre.preimage_of_isOpenMap (continuous_apply n) (isOpenMap_eval n) hMeagre
  have hVDense : Dense V := by
    rw [dense_iff_inter_open]
    rintro W hWOpen ⟨x, hx⟩
    obtain ⟨I, s, hs, hsub⟩ := isOpen_pi_iff.mp hWOpen x hx
    -- Changing a coordinate outside the finite support keeps the point in the cylinder.
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
    obtain ⟨y, hy⟩ := hNonempty
    refine ⟨Function.update x n y, hsub ?_, mem_iUnion.mpr ⟨n, ?_⟩⟩
    · intro i hi
      have hin : i ≠ n := fun h ↦ hn (h ▸ hi)
      simpa only [Function.update_of_ne hin] using (hs i hi).2
    · simpa only [mem_preimage, Function.eval, Function.update_self] using hy
  have hComplement : IsMeagre Vᶜ := by
    apply IsNowhereDense.isMeagre
    apply (isClosed_isNowhereDense_iff_compl.mpr ?_).2
    simpa only [compl_compl] using And.intro hVOpen hVDense
  simpa only [union_compl_self] using hVMeagre.union hComplement

end OMA.S_mo_413681

open OMA.S_mo_413681 in
theorem OMA.solution : type_of% @OMA.S_mo_413681.main := by
  intro X ι _ _
  classical
  by_cases h : BaireSpace (ι → X)
  · exact Or.inr h
  · left
    obtain ⟨U, hOpen, hNonempty, hMeagre⟩ := exists_open_meagre_set h
    have hCard : Cardinal.mk (ℕ × ι) = Cardinal.mk ι := by
      rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero,
        Cardinal.aleph0_mul_mk_eq]
    obtain ⟨e⟩ := Cardinal.eq.mp hCard
    let homeo : (ι → X) ≃ₜ (ℕ → ι → X) :=
      (Homeomorph.piCongrLeft e.symm).trans Homeomorph.piCurry
    simpa only [preimage_univ] using
      IsMeagre.preimage_of_isOpenMap homeo.continuous homeo.isOpenMap
        (countable_power_meagre hOpen hNonempty hMeagre)
