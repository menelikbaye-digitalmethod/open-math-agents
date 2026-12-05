import OMAStatements.S_mo_281844
import Mathlib
open OMA.S_mo_281844

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281844.main) := by
  intro hall
  let f : C(ℝ,ℝ) := ContinuousMap.id ℝ
  let H : C(ℝ × unitInterval,ℝ) := ⟨fun z => z.1 + z.2.val, by fun_prop⟩
  let g : C(ℝ,ℝ) := ⟨fun x => x+1, by fun_prop⟩
  let L : C(PB f × unitInterval,ℝ × ℝ) := ⟨fun z => (H (z.1.val.1,z.2), (1-z.2.val)*z.1.val.2.2), by fun_prop⟩
  have h0 : ∀ x, H (x,0) = f x := by intro x; change x + 0 = x; ring
  have h1 : ∀ x, H (x,1) = g x := by intro x; rfl
  have hs : ∀ z : PB f, L (z,0) = z.val.2 := by
    intro z
    apply Prod.ext
    · exact (h0 _).trans z.property
    · change (1-(0:ℝ))*_ = _; ring
  obtain ⟨e, he⟩ := hall ℝ ℝ f g H h0 h1 L hs (fun _ => rfl)
  let a : PB f := ⟨(0,0,0),rfl⟩
  let b : PB f := ⟨(0,0,1),rfl⟩
  have eq : e (a,1) = e (b,1) := by
    rw [he, he]
    apply Subtype.ext
    change ((0,(1:unitInterval)), (H (0,1),(1-(1:ℝ))*0)) = ((0,1),(H (0,1),(1-1)*1))
    norm_num
  have bad := congrArg (fun z : PB f × unitInterval => z.1.val.2.2) (e.injective eq)
  change (0:ℝ) = 1 at bad
  norm_num at bad
