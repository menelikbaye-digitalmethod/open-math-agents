import OMAStatements.S_mo_513086
import Mathlib
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_513086.main := by
  intro C _ P _ z h X Y hf
  obtain ⟨f⟩ := hf
  by_contra hn
  rcases h with ⟨d, hd, hp⟩ | ⟨d, hd, hp⟩
  · have a : (X,Y) ⟶ (Y,Y) := ⟨f, 𝟙 Y⟩
    have b := leOfHom (d.map a)
    rw [hd] at b
    exact (not_lt_of_ge b) (hp X Y hn)
  · have a : (X,X) ⟶ (X,Y) := ⟨𝟙 X, f⟩
    have b := leOfHom (d.map a.op)
    change d.obj (Opposite.op (X,Y)) ≤ d.obj (Opposite.op (X,X)) at b
    rw [hd] at b
    exact (not_lt_of_ge b) (hp X Y hn)
