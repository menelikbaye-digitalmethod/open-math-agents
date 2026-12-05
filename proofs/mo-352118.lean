import OMAStatements.S_mo_352118
import Mathlib
open OMA.S_mo_352118
open FreeAbelianGroup

theorem OMA.solution : type_of% @OMA.S_mo_352118.main := by
  intro G _ H
  classical
  apply le_antisymm
  · apply (AddMonoidHom.range_le_ker_iff _ _).2
    ext s
    cases s with
    | inl p =>
      have e : coset H p.2 = coset H (p.1.val * p.2) := Quotient.sound (QuotientGroup.rightRel_apply.mpr (by simpa using p.1.property))
      simp [delta, boundary, edge, e]
    | inr p => simp [delta, boundary, edge]
  · let R := (delta H).range
    let q := QuotientAddGroup.mk' R
    have rel (s : (H × G) ⊕ (G × G × G)) : q (delta H (of s)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩
    have tri (x y z : G) : -q (edge y z) + q (edge x z) - q (edge x y) = 0 := by
      simpa [delta] using rel (.inr (x,y,z))
    have he (h : H) (g : G) : q (edge (h.val*g) g) = 0 := by simpa [delta] using rel (.inl (h,g))
    let v : Cosets H → Edges G ⧸ R := Quotient.lift (fun x => q (edge 1 x)) (by
      intro x y hxy
      let h : H := ⟨y*x⁻¹, QuotientGroup.rightRel_apply.mp hxy⟩
      have hy : q (edge y x) = 0 := by simpa [h] using he h x
      have t := tri 1 y x
      rw [hy, neg_zero, zero_add, sub_eq_zero] at t
      exact t)
    have factor : (lift v).comp (boundary H) = q := by
      ext p
      change (lift v) (boundary H (of p)) = q (of p)
      simp [boundary]
      change q (edge 1 p.2) - q (edge 1 p.1) = q (edge p.1 p.2)
      apply sub_eq_zero.mp
      calc
        _ = -q (edge p.1 p.2) + q (edge 1 p.2) - q (edge 1 p.1) := by abel
        _ = 0 := tri 1 p.1 p.2
    intro x hx
    apply (QuotientAddGroup.eq_zero_iff _).1
    change q x = 0
    rw [← factor, AddMonoidHom.comp_apply, (show boundary H x = 0 from hx), map_zero]
