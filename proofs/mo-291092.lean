import OMAStatements.S_mo_291092

-- Lean formalization of the conditional-expectation identity discussed by Bjørn Kjos-Hanssen.
-- Source: https://mathoverflow.net/questions/291092/stopping-time-property
-- Credit: @gallak87

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_291092.main := by
  intro Ω m μ hμ F X hm hu hc T hT hX t
  dsimp only
  let stopped := hT.min_const t
  let A : Set Ω := {ω | t ≤ T ω}
  let Y : Ω → ℝ := fun ω => X (T ω) ω
  have hF : stopped.measurableSpace ≤ F t := by
    change (hT.min_const t).measurableSpace ≤ F t
    rw [hT.measurableSpace_min_const]
    exact inf_le_right
  have hA : MeasurableSet[F t] A := by
    convert (hT.measurableSet_lt t).compl using 1
    ext ω
    simp [A, not_lt]
  have trace (s : Set Ω) (hs : MeasurableSet[F t] s) (hsub : s ⊆ A) :
      MeasurableSet[stopped.measurableSpace] s := by
    refine (hT.measurableSet_min_const_iff s).2 ⟨?_, hs⟩
    refine (hT.measurableSet s).2 ⟨le_iSup F.seq t s hs, fun i => ?_⟩
    by_cases hti : t ≤ i
    · exact (F.mono hti _ hs).inter (hT i)
    · have hempty : s ∩ {ω | (T ω : WithTop ℝ≥0∞) ≤ i} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        exact hti ((hsub hω.1).trans (WithTop.coe_le_coe.mp hω.2))
      rw [hempty]
      exact @MeasurableSet.empty Ω (F i)
  have hAG : MeasurableSet[stopped.measurableSpace] A := trace A hA Set.Subset.rfl
  have eqOn : condExp stopped.measurableSpace μ Y =ᵐ[μ.restrict A] condExp (F t) μ Y :=
    condExp_ae_eq_restrict_of_measurableSpace_eq_on (hF.trans (F.le t)) (F.le t) hAG
      (fun s => ⟨fun h => hF _ h, fun h => trace _ h Set.inter_subset_left⟩)
  have eqInd := (ae_eq_restrict_iff_indicator_ae_eq (F.le t _ hA)).1 eqOn
  have sol := (condExp_indicator (m := stopped.measurableSpace) hX hAG).trans eqInd
  filter_upwards [sol] with ω hω
  exact congrArg (fun x => {u | T u < t}.indicator Y ω + x) hω
