import OMAStatements.S_mo_338389

open MeasureTheory OMA.S_mo_338389

theorem OMA.solution : type_of% @OMA.S_mo_338389.main := by
  classical
  intro X Y _ _ _ _ μ _ _
  refine ⟨fun K => ?_, fun K L hK hL ht => ?_⟩
  · let a : X := Classical.arbitrary X
    refine ⟨fun y x => if x = a then K y x + 1 else K y x, fun h => ?_, fun g => funext fun y => ?_⟩
    · simpa using congrFun (congrFun h (Classical.arbitrary Y)) a
    · exact integral_congr_ae <| (μ.ae_ne a).mono fun x hx => by simp [hx]
  have he (y : Y) : K y =ᵐ[μ] L y :=
    (hK y).ae_eq_of_forall_setIntegral_eq _ _ (hL y) fun s hs hm => by
      simpa only [transform, ← Set.indicator_mul_right, mul_one, integral_indicator hs] using
        congrFun (ht s hs hm) y
  exact ⟨he, fun hKC hLC => funext fun y => Measure.eq_of_ae_eq (he y) (hKC y) (hLC y)⟩
