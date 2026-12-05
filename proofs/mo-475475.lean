import OMAStatements.S_mo_475475
import Mathlib
open OMA.S_mo_475475

theorem OMA.solution : type_of% @OMA.S_mo_475475.main := by
  intro L _ _
  constructor
  · intro B
    constructor
    · intro h x y z
      exact congrArg Prod.fst (h (0,x) (0,y) (0,z))
    · intro h u v w
      apply Prod.ext
      · exact h _ _ _
      · exact lie_jacobi u.2 v.2 w.2
  have changeLift (c d : Cocycles L) :
      Quotient.mk (cohomologySetoid L) c = Quotient.mk (cohomologySetoid L) d ↔
      ∃ f : L →ₗ[ℝ] ℝ, ∀ u v, shift L f (bracket L d.form u v) = bracket L c.form (shift L f u) (shift L f v) := by
    constructor
    · intro h
      obtain ⟨f,hf⟩ := Quotient.exact h
      refine ⟨f, fun u v => Prod.ext ?_ rfl⟩
      change d.form u.2 v.2 + f ⁅u.2,v.2⁆ = c.form u.2 v.2
      rw [hf]; ring
    · rintro ⟨f,h⟩
      apply Quotient.sound
      exact ⟨f, fun x y => eq_sub_of_add_eq (congrArg Prod.fst (h (0,x) (0,y)))⟩
  refine ⟨changeLift, ?_⟩
  constructor
  · intro h c
    exact (changeLift c (zeroCocycle L)).mp (Subsingleton.elim _ _)
  · intro h
    have hz (c : Cocycles L) := (changeLift c (zeroCocycle L)).mpr (h c)
    constructor
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun c d => (hz c).trans (hz d).symm
