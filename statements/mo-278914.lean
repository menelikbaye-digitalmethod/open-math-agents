import Mathlib

/-!
# A functorial test for irreducibility

Source: https://mathoverflow.net/questions/278914

Let S be the Sierpiński space and let V be the closed subspace of S × S formed
by deleting (true, true). The two axes are maps S → V. Applying the covariant
representable functor C(X, −) to these axes gives two maps into C(X, V).
A space X is irreducible exactly when it is inhabited and those two maps
are jointly surjective.
-/

namespace OMA.S_mo_278914

abbrev Fork := {p : Prop × Prop // ¬ (p.1 ∧ p.2)}

def left : C(Prop, Fork) where
  toFun p := ⟨(p, False), by simp⟩
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk (by simp)

def right : C(Prop, Fork) where
  toFun p := ⟨(False, p), by simp⟩
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk (by simp)

theorem main : ∀ (X : Type) [TopologicalSpace X],
    IsIrreducible (Set.univ : Set X) ↔ Nonempty X ∧
      ∀ g : C(X, Fork),
        (∃ f : C(X, Prop), left.comp f = g) ∨
        (∃ f : C(X, Prop), right.comp f = g) := by
  sorry

end OMA.S_mo_278914
