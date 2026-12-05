import OMAStatements.S_mo_397214
import Mathlib
open OMA.S_mo_397214
private def f (g : G) : K := if g.2 0 = 0 then 0 else 1
private def t : G := (1, Equiv.swap 0 1)
private theorem add_f : ∀ g h : G, f (g*h) = f g + f h := by decide
private theorem ft : f t = 1 := by decide
private theorem fone : f 1 = 0 := by decide
private theorem tt : t*t = 1 := by decide
private theorem twice : ∀ x : K, x + x = 0 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_397214.main := by
  constructor
  · refine ⟨f, add_f, ?_⟩
    rintro ⟨c,h⟩
    have := h t
    simp [ft] at this
  · refine ⟨fun g h => f g * f h, ?_, ?_⟩
    · intro g h i
      change f h * f i + f (g*h) * f i + f g * f (h*i) + f g * f h = 0
      rw [add_f, add_f]
      generalize f g = x
      generalize f h = y
      generalize f i = z
      revert x y z
      decide
    · rintro ⟨u,h⟩
      have h1 := h 1 1
      simp [fone, twice] at h1
      have h2 := h t t
      simp [ft, tt, ← h1, twice] at h2
