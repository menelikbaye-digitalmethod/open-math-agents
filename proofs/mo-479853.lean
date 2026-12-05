import OMAStatements.S_mo_479853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479853.main := by
  intro k _ _ V _ _ _ H irr U hN unip
  obtain ⟨m,F,h0,hm,hmono,hf⟩ := unip
  let W : Submodule (AlgebraicClosure k) V := {
    carrier := {v | ∀ u : U, u.val.val v = v}
    zero_mem' := by simp
    add_mem' := by intro a b ha hb u; rw [map_add, ha u, hb u]
    smul_mem' := by intro c a ha u; rw [map_smul, ha u] }
  have inv : ∀ h : H, ∀ v ∈ W, h.val v ∈ W := by
    intro h v hv u
    let t : U := ⟨h⁻¹ * u.val * (h⁻¹)⁻¹, hN.conj_mem _ u.property _⟩
    have eq : u.val * h = h * t.val := by dsimp [t]; group
    exact (congrArg (fun g : H => g.val v) eq).trans (congrArg (fun x => h.val x) (hv t))
  have topW : W = ⊤ := by
    rcases irr W inv with hb | ht
    · have aux : ∀ i ≤ m, F i = ⊥ := by
        intro i hi
        induction i with
        | zero => exact h0
        | succ i ih =>
          apply le_bot_iff.mp
          intro v hv
          have hvW : v ∈ W := by
            intro u
            have z := hf i (by omega) u v hv
            rw [ih (by omega)] at z
            exact sub_eq_zero.mp z
          rwa [hb] at hvW
      exact hb.trans ((aux m le_rfl).symm.trans hm)
    · exact ht
  apply le_bot_iff.mp
  intro u hu
  change u = 1
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  have hv : v ∈ W := by simp [topW]
  exact hv ⟨u, hu⟩
