import Mathlib

/-!
# A125696 — Almost all finite categories are monoids

See https://oeis.org/A125696 and Geoff Cruttwell and Réjean Leblanc's presentation,
https://www.reluctantm.com/gcruttw/publications/ams2014CruttwellCountingFiniteCats.pdf.
The presentation formulates the conjecture that the proportion of one-object categories
among isomorphism classes with exactly `n` morphisms tends to one.
-/

namespace OMA.S_oeis_a125696

/-- An arrow table for a category whose `n` morphisms are labelled by `Fin n`.
The source and target of an arrow are the identity arrows of its endpoints.
The table order in `compose f g` means first `f`, then `g`. -/
structure ArrowTable (n : ℕ) where
  source : Fin n → Fin n
  target : Fin n → Fin n
  compose : Fin n → Fin n → Option (Fin n)
  composable : ∀ f g, (∃ h, compose f g = some h) ↔ target f = source g
  endpoints : ∀ f g h, compose f g = some h → source h = source f ∧ target h = target g
  sourceIdentity : ∀ f, compose (source f) f = some f
  targetIdentity : ∀ f, compose f (target f) = some f
  associative : ∀ f g h,
    (compose f g).bind (fun fg => compose fg h) =
      (compose g h).bind (fun gh => compose f gh)

/-- Two tables represent isomorphic categories when a relabelling preserves the category
operations. -/
def Isomorphic {n : ℕ} (C D : ArrowTable n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ f, σ (C.source f) = D.source (σ f)) ∧
    (∀ f, σ (C.target f) = D.target (σ f)) ∧
    (∀ f g, Option.map σ (C.compose f g) = D.compose (σ f) (σ g))

/-- A category with one object, represented by its sole identity arrow. -/
def HasOneObject {n : ℕ} (C : ArrowTable n) : Prop :=
  ∃ e, ∀ f, C.source f = e ∧ C.target f = e

/-- The number of category isomorphism classes with `n` morphisms (A125696). -/
noncomputable def categoryCount (n : ℕ) : ℕ :=
  Nat.card (Quot (Isomorphic (n := n)))

/-- The number of monoid isomorphism classes with `n` elements (A058129). -/
noncomputable def monoidCount (n : ℕ) : ℕ :=
  Nat.card (Quot (fun C D : {C : ArrowTable n // HasOneObject C} => Isomorphic C.val D.val))

/-- The proportion of one-object categories tends to one. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (monoidCount n : ℝ) / (categoryCount n : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a125696
