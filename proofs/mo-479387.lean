import OMAStatements.S_mo_479387
import Mathlib
open OMA.S_mo_479387
namespace OMA.S_mo_479387
private def lab (u : Sheet) : Deck := if u = 0 then 0 else 2
private def bandAt (x : Sheet) : Sheet ≃ Arrow x x where
  toFun u := ⟨lab u, by
    have h : ∀ u : Sheet, parity (lab u) = 0 := by decide
    rw [h, zero_add]⟩
  invFun a := if a.val = 0 then 0 else 1
  left_inv := by
    exact (by decide : ∀ u : Sheet, (if lab u = 0 then 0 else 1) = u)
  right_inv := by
    intro a
    apply Subtype.ext
    have h' : parity a.val = 0 := by simpa using a.property
    exact (by decide : ∀ d : Deck, parity d = 0 → lab (if d = 0 then 0 else 1) = d) _ h'
end OMA.S_mo_479387

theorem OMA.solution : type_of% @OMA.S_mo_479387.main := by
  refine ⟨?_, ⟨bandAt, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    have h : ∀ x y : Sheet, ∃ d : Deck, parity d + x = y := by decide
    obtain ⟨d, hd⟩ := h x y
    exact ⟨⟨d, hd⟩⟩
  · intro x
    apply Subtype.ext
    rfl
  · intro x u v
    apply Subtype.ext
    exact (by decide : ∀ u v : Sheet, lab (u+v) = lab v + lab u) u v
  · intro x y a u
    apply Subtype.ext
    exact add_comm _ _
  · intro x u
    apply Subtype.ext
    rfl
  · intro x
    constructor
    intro ⟨a, ha⟩
    exact (by decide : ∀ x : Sheet, ∀ d : Deck, parity d + x = x+1 → d+d = 0 → False) x a.val a.property ha
