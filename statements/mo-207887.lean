import Mathlib

/-!
# On sentences true in all finite groups (revisited)

Source: https://mathoverflow.net/questions/207887
Credit: @huddster2000

Let `w(x, y, z)` be a group word in three variables, i.e. an element of the free group on
three generators, evaluated in a group by substituting group elements for the generators.
The open questions asked are:

(a) Is `(∀ x y)(∃ z) w(x, y, z) = 1` true in every group if it is true in every finite
group?

(b) Is `(∃ x)(∀ y z) w(x, y, z) = 1` true in every group if it is true in every finite
group?

The statement below asserts that both (a) and (b) have a positive answer, i.e. both
implications hold for every word `w`.
-/

namespace OMA.S_mo_207887

/-- Evaluate the word `w` at `x, y, z` in the group `G`. -/
def eval {G : Type} [Group G] (w : FreeGroup (Fin 3)) (x y z : G) : G :=
  FreeGroup.lift ![x, y, z] w

theorem main :
    (∀ w : FreeGroup (Fin 3),
      (∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z : G, eval w x y z = 1) →
      (∀ (G : Type) [Group G], ∀ x y : G, ∃ z : G, eval w x y z = 1)) ∧
    (∀ w : FreeGroup (Fin 3),
      (∀ (G : Type) [Group G] [Finite G], ∃ x : G, ∀ y z : G, eval w x y z = 1) →
      (∀ (G : Type) [Group G], ∃ x : G, ∀ y z : G, eval w x y z = 1)) := by
  sorry

end OMA.S_mo_207887
