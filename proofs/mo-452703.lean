import OMAStatements.S_mo_452703
import Mathlib

open OMA.S_mo_452703

theorem OMA.solution : type_of% @OMA.S_mo_452703.main := by
  have he : leftProd = rightProd := by ext x; exact mul_assoc _ _ _
  refine ⟨he, ?_⟩
  rw [← he]
  let f : C(Circle, C(T, Circle)) := ⟨fun z => ContinuousMap.const T z * leftProd, by fun_prop⟩
  let g : C(C(T, Circle), Circle) := ⟨fun k => k (1,1,1), by fun_prop⟩
  have hgf (z : Circle) : g (f z) = z := by simp [f,g,leftProd]
  have hf : f 1 = leftProd := by ext x; simp [f]
  have e := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv (x := (1 : Circle)) ⟨0, Circle.exp_zero⟩
  have hne : Nontrivial (AddSubgroup.zmultiples (2 * Real.pi)) := by
    refine ⟨⟨0, ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩, ?_⟩⟩
    intro h
    have := congrArg Subtype.val h
    change (0 : ℝ) = 2 * Real.pi at this
    linarith [Real.pi_pos]
  have hn := e.toEquiv.nontrivial
  obtain ⟨a,b,hab⟩ := @exists_pair_ne (FundamentalGroup Circle 1) hn
  change Path.Homotopic.Quotient (1 : Circle) 1 at a b
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      rw [← hf]
      refine ⟨p.map f.continuous, q.map f.continuous, ?_⟩
      intro h
      apply hab
      apply Quotient.sound
      obtain ⟨H⟩ := h.map g
      refine ⟨{ toFun := H, continuous_toFun := H.continuous, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
      · intro t
        exact (H.map_zero_left t).trans (hgf _)
      · intro t
        exact (H.map_one_left t).trans (hgf _)
      · intro t x hx
        exact (H.prop' t x hx).trans (hgf _)
