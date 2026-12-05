import OMAStatements.S_mo_286517

import Mathlib
open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_286517.main := by
  classical
  intro k hk
  let F := GaloisField 2 k
  letI : Fintype F := Fintype.ofFinite _
  let g : F ↪ F × F := ⟨fun x => (x,x⁻¹),fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨by rw [Module.finrank_prod,GaloisField.finrank 2 hk]; omega,
    (univ.erase (0:F)).map g,?_,?_⟩
  · rw [card_map,card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card]
    rw [GaloisField.card 2 k hk]
  · intro a ha b hb c hc d hd hab hac had hbc hbd hcd hsum
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hc
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hd
    simp only [mem_erase,mem_univ,true_and,and_true] at hx hy hz ht
    have e₁ := congrArg Prod.fst hsum
    have e₂ := congrArg Prod.snd hsum
    change x+y+z+t=0 at e₁
    change x⁻¹+y⁻¹+z⁻¹+t⁻¹=0 at e₂
    have coeff : y*z*t+x*z*t+x*y*t+x*y*z=0 := by
      linear_combination x*y*z*t*e₂ - (y*z*t)*(inv_mul_cancel₀ hx) - (x*z*t)*(inv_mul_cancel₀ hy) - (x*y*t)*(inv_mul_cancel₀ hz) - (x*y*z)*(inv_mul_cancel₀ ht)
    have eq : (x+y)*(x+z)*(y+z)=0 := by
      linear_combination (x*y+x*z+y*z)*e₁ - coeff
    have neg (u v : F) (hh : u+v=0) : u=v := by
      calc u = -v := eq_neg_of_add_eq_zero_left hh
           _ = _ := CharTwo.neg_eq _
    rcases mul_eq_zero.mp eq with he|he
    · rcases mul_eq_zero.mp he with hh|hh
      · exact hab (congrArg g (neg _ _ hh))
      · exact hac (congrArg g (neg _ _ hh))
    · exact hbc (congrArg g (neg _ _ he))
