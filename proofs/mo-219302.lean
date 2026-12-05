import OMAStatements.S_mo_219302
import Mathlib

namespace Ladder219302
open OMA.S_mo_219302
abbrev V := Fin 8

def R (x y : V) : Prop := x ≠ y ∧ (y = x+1 ∨ x = y+1 ∨ y = x+4)
instance : DecidableRel R := fun x y => by unfold R; infer_instance

def G : SimpleGraph V where
  Adj := R
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel R)

private def square (i : ℕ) : V := if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 5 else 4

lemma girth4 : HasGirth G 4 := by
  constructor
  · refine ⟨by decide, square, ?_, ?_, by decide⟩
    · intro i hi j hj h
      change i < 4 at hi
      change j < 4 at hj
      revert h
      interval_cases i <;> interval_cases j <;> decide
    · intro i hi
      have : i ≤ 2 := by omega
      interval_cases i <;> decide
  · rintro k ⟨hk, f, _, h, last⟩
    by_contra! small
    have : k = 3 := by omega
    subst k
    exact (by decide : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) _ _ _ (h 0 (by decide)) (h 1 (by decide)) last

lemma diameter2 : HasDiameter G 2 := by
  constructor
  · intro x y
    rcases (by decide : ∀ a b : V, a = b ∨ G.Adj a b ∨ ∃ z, G.Adj a z ∧ G.Adj z b) x y with e|h|⟨z,h1,h2⟩
    · exact ⟨0, by decide, fun _ => x, rfl, e, by simp⟩
    · refine ⟨1, by decide, fun i => if i=0 then x else y, by simp, by simp, ?_⟩
      intro i hi
      have : i = 0 := by omega
      simpa [this] using h
    · refine ⟨2, by decide, fun i => if i=0 then x else if i=1 then z else y, by simp, by simp, ?_⟩
      intro i hi
      interval_cases i <;> simp_all
  · intro d h
    obtain ⟨k,hk,f,h0,he,ha⟩ := h 0 2
    by_contra! hd
    have : k ≤ 1 := by omega
    interval_cases k
    · rw [h0] at he
      contradiction
    · have he' := ha 0 (by decide)
      rw [h0, show 0+1=1 by decide, he] at he'
      exact (by decide : ¬ G.Adj 0 2) he'

end Ladder219302

open OMA.S_mo_219302 Ladder219302 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219302.main) := by
  intro h
  have b := (h V G 4 2 3 3 (by decide) girth4 diameter2 (by decide) (by decide)).2.1
  exact (by decide : ¬ (Fintype.card V ≤ nEven (2*2) 3)) b
