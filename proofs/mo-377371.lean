import OMAStatements.S_mo_377371
import Mathlib
open OMA.S_mo_377371 Complex
theorem OMA.solution : type_of% @OMA.S_mo_377371.main := by
 constructor
 · intro a b c
   refine ⟨(-b/2, -I*(a+c)/2, (a-c)/2), ?_, ?_⟩
   · intro t
     simp only [vel, neg_mul, mul_div_assoc']
     ring_nf <;> simp [I_sq] <;> ring
   · rintro ⟨x,y,z⟩ h
     have h0 := h 0
     have h1 := h 1
     have hm := h (-1)
     simp [vel] at h0 h1 hm
     apply Prod.ext
     · dsimp; linear_combination (hm-h1)/4
     · apply Prod.ext
       · dsimp; linear_combination -I/4*(h1+hm) + y*I_sq
       · dsimp; linear_combination (h1+hm)/4-h0
 · intro p q r s hd v t ht
   unfold vel act
   dsimp only
   field_simp
   ring_nf <;> simp [I_sq] <;> ring
