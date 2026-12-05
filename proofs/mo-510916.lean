import OMAStatements.S_mo_510916
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510916.main := by
  intro X S _ _ _ r τ h c s x y hs ht
  obtain ⟨p,q,hp,_⟩ := hs
  obtain ⟨a,b,_,hb⟩ := ht
  have he : (s * τ x) * τ y = (s * τ (r (x,y)).1) * τ (r (x,y)).2 := by
    rw [mul_assoc, h x y, ← mul_assoc]
  exact ⟨p * τ (r (x,y)).1, τ (r (x,y)).2 * b, by rw [← mul_assoc, hp], by rw [← mul_assoc, ← he, hb]⟩
