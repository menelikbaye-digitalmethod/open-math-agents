import OMAStatements.S_mse_4250823

open CategoryTheory
open OMA.S_mse_4250823

theorem OMA.solution : type_of% @OMA.S_mse_4250823.main := by
  intro inst
  constructor
  · rintro X ⟨a, b, h⟩
    apply summable_of_ne_finset_zero (s := Finset.Icc a b)
    intro i hi
    have hz := h i (by simpa using hi)
    let _ := ModuleCat.isZero_iff_subsingleton.mp hz
    simp [eulerTerm, Module.finrank_zero_of_subsingleton]
  · let K : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
      { X := fun _ => ModuleCat.of ℚ ℚ
        d := fun _ _ => 0 }
    let X := (DerivedCategory.Q (C := ModuleCat.{0} ℚ)).obj K
    have e (i : ℤ) :
        (DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) i).obj X ≅ ModuleCat.of ℚ ℚ :=
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) i).app K ≪≫
        (K.sc i).leftHomologyIso.symm ≪≫
        (ShortComplex.LeftHomologyData.ofZeros (K.sc i) rfl rfl).leftHomologyIso
    refine ⟨X, fun i => ⟨e i⟩, ?_⟩
    intro hs
    have hf := Summable.hasFiniteSupport_of_discreteTopology (eulerTerm X) hs
    have he (i : ℤ) : eulerTerm X i = (Int.negOnePow i : ℤ) := by
      unfold eulerTerm
      rw [(e i).toLinearEquiv.finrank_eq]
      simp
    have hfull : Function.support (eulerTerm X) = Set.univ := by
      ext i
      simp [Function.mem_support, he]
    change (Function.support (eulerTerm X)).Finite at hf
    rw [hfull] at hf
    exact Set.infinite_univ hf
