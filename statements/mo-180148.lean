import Mathlib

/-! # Latching space functor in Reedy model structure
https://mathoverflow.net/questions/180148

We characterize when the canonical latching map is an isomorphism, by the
colimit universal property. A proper direct map to [n] is determined by
its image, a nonempty proper face, and factorizations are inclusions.
Since the object on each face is the coproduct of A indexed by its
vertices, a cocone to X consists of arrows A ⟶ X for the vertices of
each face, compatible under inclusions. The canonical cocone is given by
the summand inclusions into the coproduct over all vertices. These maps
are natural in A. Only finite coproducts are needed, not a model structure.
-/
namespace OMA.S_mo_180148
open CategoryTheory CategoryTheory.Limits

abbrev Face (n : ℕ) := {s : Finset (Fin (n+1)) // s.Nonempty ∧ s ≠ Finset.univ}

variable {C : Type*} [Category C] [HasFiniteCoproducts C]

def LatchingIso (A : C) (n : ℕ) : Prop :=
  ∀ (X : C) (legs : (s : Face n) → ↥s.val → (A ⟶ X)),
    (∀ (s t : Face n) (h : s.val ⊆ t.val) (i : ↥s.val), legs s i = legs t ⟨i.val, h i.property⟩) →
    ∃! f : (∐ fun _ : Fin (n+1) => A) ⟶ X,
      ∀ (s : Face n) (i : ↥s.val), Limits.Sigma.ι (fun _ : Fin (n+1) => A) i.val ≫ f = legs s i

theorem main : ∀ (A : C) (n : ℕ), LatchingIso A n ↔ 0 < n ∨ Nonempty (IsInitial A) := by sorry
end OMA.S_mo_180148
