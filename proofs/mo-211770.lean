import OMAStatements.S_mo_211770

open scoped unitInterval

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211770.main) := by
  classical
  intro h
  let X := ULift.{0} ℤ
  letI : TopologicalSpace X := ⊤
  letI : AddAction ℤ X := {
    vadd := fun g x => ⟨g + x.down⟩
    zero_vadd := fun x => ULift.ext _ _ (zero_add _)
    add_vadd := fun g k x => ULift.ext _ _ (add_assoc _ _ _) }
  letI : ContinuousVAdd ℤ X := ⟨continuous_top⟩
  have ht (x y : X) : ∃ g : ℤ, g +ᵥ x = y :=
    ⟨y.down - x.down, ULift.ext _ _ (sub_add_cancel _ _)⟩
  let o : X := ⟨0⟩
  have hf (g k : ℤ) (he : ∀ x : X, g +ᵥ x = k +ᵥ x) : g = k := by
    have eq := congrArg ULift.down (he o)
    exact add_right_cancel (show g + 0 = k + 0 from eq)
  let H : C(Unit × I, X) :=
    ⟨fun z => ⟨if z.2 = 0 then 0 else 1⟩, continuous_top⟩
  let a : C(Unit, ℤ) := ContinuousMap.const _ 0
  obtain ⟨L, _, hl⟩ := h ℤ X ht hf o Unit a H (by intro y; apply ULift.ext; simp [H, a, o])
  have hc : Continuous (fun t : I => L ((), t)) :=
    L.continuous.comp (continuous_const.prodMk continuous_id)
  have he : L ((), 0) = L ((), 1) := PreconnectedSpace.constant inferInstance hc
  have h0 := congrArg ULift.down (hl () 0)
  have h1 := congrArg ULift.down (hl () 1)
  change L ((), 0) + 0 = (if (0 : I) = 0 then 0 else 1) at h0
  change L ((), 1) + 0 = (if (1 : I) = 0 then 0 else 1) at h1
  simp at h0 h1
  omega
