import OMAStatements.S_mo_281097
import Mathlib
open OMA.S_mo_281097
theorem OMA.solution : type_of% @OMA.S_mo_281097.main := by
  let f : T × T →+ T := AddMonoidHom.mk' (fun z => (z.1.1, (z.2.1 : ZMod 2), z.1.2.2)) (by intro a b; simp)
  refine ⟨f, AddMonoidHom.fst _ _, ?_, fun x => ⟨(x,0), rfl⟩, ?_⟩
  · rintro ⟨a,s,u⟩
    refine ⟨((a,0,u),((s.val : ℤ),0,0)), ?_⟩
    change (a, ((s.val : ℤ) : ZMod 2), u) = _
    simp
  · intro h
    have hm : ((0,1,0) : T) ∈ f '' (P ×ˢ P) := by rw [h]; rfl
    obtain ⟨⟨x,y⟩, hy, he⟩ := hm
    have hz : y.1 = 0 := hy.2
    have hs := congrArg (fun z : T => z.2.1) he
    change (y.1 : ZMod 2) = 1 at hs
    simp [hz] at hs
