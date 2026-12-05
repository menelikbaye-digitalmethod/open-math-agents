import OMAStatements.S_mo_281613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281613.main := by
  intro X Y Z _ _ _ _ _ _ A B
  constructor
  · refine ⟨B.toLinearMap.quotKerEquivRange, ?_, ?_, ?_, ?_⟩
    · intro u
      exact B.toLinearMap.quotKerEquivRange_apply_mk u
    · intro u v
      rw [Submodule.Quotient.eq]
      change B u = B v ↔ B (u - v) = 0
      rw [map_sub, sub_eq_zero]
    · exact Submodule.Quotient.norm_mk_le B.ker
    · intro q ε hε
      obtain ⟨u, hu, hn⟩ := Submodule.Quotient.norm_mk_lt q hε
      refine ⟨u, ?_, hn⟩
      rw [← hu]
      exact (B.toLinearMap.quotKerEquivRange_apply_mk u).symm
  · intro E lift f g
    have hz (u : X) (h : B u = g.val) : u - E g ∈ B.ker := by
      change B (u - E g) = 0
      rw [map_sub, h, lift, sub_self]
    constructor
    · refine ⟨{ toFun := fun u => ⟨⟨u.val - E g, hz _ u.property.2⟩, ?_⟩
                invFun := fun v => ⟨v.val.val + E g, ?_, ?_⟩
                left_inv := ?_
                right_inv := ?_ }, fun _ => rfl⟩
      · change A (u.val - E g) = _
        rw [map_sub, u.property.1]
      · rw [map_add, v.property, sub_add_cancel]
      · have hb : B v.val.val = 0 := v.val.property
        rw [map_add, hb, zero_add, lift]
      · intro u
        apply Subtype.ext
        exact sub_add_cancel _ _
      · intro v
        apply Subtype.ext
        apply Subtype.ext
        exact add_sub_cancel_right _ _
    · intro C _ bound u ha hb
      have h := bound ⟨u - E g, hz u hb⟩
      change ‖u - E g‖ ≤ C * ‖A (u - E g)‖ at h
      rw [map_sub, ha] at h
      calc
        ‖u‖ = ‖(u - E g) + E g‖ := by rw [sub_add_cancel]
        _ ≤ ‖u - E g‖ + ‖E g‖ := norm_add_le _ _
        _ ≤ _ := add_le_add h (E.le_opNorm g)
