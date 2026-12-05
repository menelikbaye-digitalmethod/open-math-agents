import OMAStatements.S_mo_420964
import Mathlib
open CliffordAlgebra OMA.S_mo_420964

theorem OMA.solution : type_of% @OMA.S_mo_420964.main := by
  intro m hm Q hQ e ρ hρ g l w W
  have hprod (s : List (Fin m)) : (s.map g).prod ∈ evenOdd Q (s.length : ZMod 2) := by
    induction s with
    | nil => exact (even Q).one_mem
    | cons i s ih =>
      simpa [g,add_comm] using evenOdd_mul_le Q 1 (s.length : ZMod 2) (Submodule.mul_mem_mul (ι_mem_evenOdd_one Q (e i)) ih)
  have hw : w ∈ evenOdd Q (m : ZMod 2) := by simpa [w,l] using hprod l
  have hc (i : Fin m) := evenOdd_mul_le Q (m : ZMod 2) 1 (Submodule.mul_mem_mul hw (ι_mem_evenOdd_one Q (e i)))
  refine ⟨?_,hc,?_,?_⟩
  · simp [w,W,map_list_prod,List.map_map,Function.comp_def]
  · rintro ⟨k,hk⟩ i
    have hh : (m : ZMod 2) + 1 = 0 := by
      rw [hk]
      push_cast
      rw [show (2 : ZMod 2) = 0 by decide]
      simp only [zero_mul,zero_add]
      decide
    change w * g i ∈ evenOdd Q 0
    exact hh ▸ hc i
  · intro d hd
    have act (s : List (Fin m)) (p : ZMod 2) (x : Forms m) (hx : x ∈ grades m p) :
        (s.map (fun i => ρ (g i))).prod x ∈ grades m ((s.length : ZMod 2) + p) := by
      induction s generalizing p x with
      | nil => simpa using hx
      | cons i s ih => simpa [g,add_assoc,add_left_comm,add_comm,Module.End.mul_apply] using hρ i _ _ (ih p x hx)
    apply Submodule.sum_mem
    intro i _
    simpa [W,l] using act l 1 _ (by simpa using hρ i 0 _ (hd i))
