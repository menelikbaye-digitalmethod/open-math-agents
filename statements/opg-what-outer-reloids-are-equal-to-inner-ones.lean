import Mathlib

/-!
# Which outer reloids are equal to inner ones

Source: https://www.openproblemgarden.org/op/what_outer_reloids_are_equal_to_inner_ones
Victor Porton, Algebraic General Topology, Theorems 6.25, 6.28, 8.15 and Section 8.2:
https://math.portonvictor.org/binaries/volume-1-texmacs.pdf

The source asks for a characterization. The right side gives a criterion
using ordinary relations and finite unions of rectangles. For a funcoid
induced by an ordinary relation, it specializes to that relation itself
being a finite union of rectangles.
-/

-- Credit: @Katsurado
namespace OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones

/-- The powerset contact presentation of a funcoid (Porton, Theorem 6.28(2)). -/
structure Funcoid (A B : Type*) where
  contact : Set A → Set B → Prop
  empty_left : ∀ Y, ¬contact ∅ Y
  empty_right : ∀ X, ¬contact X ∅
  union_left : ∀ X U Y, contact (X ∪ U) Y ↔ contact X Y ∨ contact U Y
  union_right : ∀ X Y V, contact X (Y ∪ V) ↔ contact X Y ∨ contact X V

/-- The ordinary relation lies above the funcoid iff it meets every contacting rectangle. -/
def Majorizes {A B : Type*} (f : Funcoid A B) (R : Set (A × B)) : Prop :=
  ∀ X Y, f.contact X Y → ∃ a ∈ X, ∃ b ∈ Y, (a,b) ∈ R

/-- Contact on ultrafilters is the extension of contact given in Theorem 6.25(2). -/
def Linked {A B : Type*} (f : Funcoid A B) (u : Ultrafilter A) (v : Ultrafilter B) : Prop :=
  ∀ X ∈ (u : Filter A), ∀ Y ∈ (v : Filter B), f.contact X Y

noncomputable def outer {A B : Type*} (f : Funcoid A B) : Filter (A × B) :=
  ⨅ R : {R : Set (A × B) // Majorizes f R}, Filter.principal R.val

noncomputable def inner {A B : Type*} (f : Funcoid A B) : Filter (A × B) :=
  ⨆ t : {uv : Ultrafilter A × Ultrafilter B // Linked f uv.1 uv.2},
    ((t.val.1 : Filter A) ×ˢ (t.val.2 : Filter B))

def rectangles {A B : Type*} (s : Finset (Set A × Set B)) : Set (A × B) :=
  {xy | ∃ i ∈ s, xy.1 ∈ i.1 ∧ xy.2 ∈ i.2}

theorem main :
    ∀ (A B : Type*) (f : Funcoid A B), inner f = outer f ↔
      ∀ R : Set (A × B), Majorizes f R →
        ∃ s : Finset (Set A × Set B), rectangles s ⊆ R ∧ Majorizes f (rectangles s) := by
  sorry

end OMA.S_opg_what_outer_reloids_are_equal_to_inner_ones
