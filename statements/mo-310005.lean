import Mathlib

/-!
# Arbitrary products of locally compact spatial locales need not be spatial

Source: https://mathoverflow.net/questions/310005

In MathOverflow question 310005 (Spatiality of products of locally compact locales), the
question asks whether Johnstone's Lemma 4.1.8 (that `X × Y` is spatial when `X, Y` are spatial
and `X` is locally compact) extends to arbitrary families `{X_α}_α` of locally compact spatial
locales: must the categorical locale product `∏_α X_α` be spatial?

Formalization choices:
- `IsSpatialLocale L` states that points `p : FrameHom L Prop` separate elements of the frame
  `L` (`∀ u v : L, (∀ p : FrameHom L Prop, p u ↔ p v) → u = v`).
- `WayBelow v u` is the standard way-below relation in a complete lattice (`∀ S, u ≤ sSup S →
  ∃ T : Finset _, (T : Set _) ⊆ S ∧ v ≤ T.sup id`), and `IsLocallyCompactLocale L` states that
  every element of the frame `L` is the supremum of the elements way-below it.
- `main` formalizes the negative answer (Isbell 1972): there exists an index type `I : Type`,
  a family `X : I → Locale.{0}` of locally compact spatial locales, and a categorical product
  `Limits.IsLimit (Limits.Fan.mk P π)` in `Locale.{0}` such that `¬ IsSpatialLocale P`.
-/

namespace OMA.S_mo_310005

open CategoryTheory Order TopologicalSpace

/-- A locale is spatial when points (`FrameHom L Prop`) separate elements of its frame. -/
def IsSpatialLocale (L : Locale.{0}) : Prop :=
  ∀ u v : L, (∀ p : FrameHom L Prop, p u ↔ p v) → u = v

/-- The way-below relation in a complete lattice. -/
def WayBelow {α : Type*} [CompleteLattice α] (v u : α) : Prop :=
  ∀ S : Set α, u ≤ sSup S → ∃ T : Finset α, (T : Set α) ⊆ S ∧ v ≤ T.sup id

/-- A locale is locally compact when its frame is continuous (every element is the supremum of
those way-below it). -/
def IsLocallyCompactLocale (L : Locale.{0}) : Prop :=
  ∀ u : L, u = sSup {v : L | WayBelow v u}

/-- There exists a family of locally compact spatial locales whose categorical locale product
is not spatial. -/
theorem main :
    ∃ (I : Type) (X : I → Locale.{0}),
      (∀ i, IsSpatialLocale (X i) ∧ IsLocallyCompactLocale (X i)) ∧
      ∃ (P : Locale.{0}) (π : ∀ i, P ⟶ X i),
        Nonempty (Limits.IsLimit (Limits.Fan.mk P π)) ∧ ¬ IsSpatialLocale P := by
  sorry

end OMA.S_mo_310005
