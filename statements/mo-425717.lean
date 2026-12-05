import Mathlib

/-!
# Ordinary and club partition properties of Erdős cardinals

Source: https://mathoverflow.net/questions/425717/
Wilson, arXiv:1807.02207, p. 2 gives the club definition used by the questioner.
A homogeneous image has a single color at each finite arity separately.
The second clause answers the second question negatively, conditionally on the
existence of an ordinary ω-Erdős cardinal, with the ordinal target ω+1.
-/

namespace OMA.S_mo_425717

universe u

/-- Every two subsets of equal finite size in the image have the same color. -/
def Homogeneous {X Y A : Type*} [LinearOrder X] [LinearOrder Y]
    (f : Finset X → A) (e : Y ↪o X) : Prop :=
  ∀ a b : Finset Y, a.card = b.card → f (a.map e.toEmbedding) = f (b.map e.toEmbedding)

/-- The ordinary finite-subset arrow relation, with an ordinal target. -/
def Arrow (ζ β : Ordinal.{u}) (α : Cardinal.{u}) : Prop :=
  ∀ f : Finset ζ.ToType → α.ord.ToType,
    ∃ e : β.ToType ↪o ζ.ToType, Homogeneous f e

/-- A regressive coloring on each club has a homogeneous subset of the given order type.
Regressivity on a nonempty finite set with positive minimum is equivalently strict
inequality with each member. There is no constraint on the empty set. -/
def ClubErdos (η : Cardinal.{u}) (β : Ordinal.{u}) : Prop :=
  Cardinal.aleph0 ≤ η ∧
    ∀ C : Set η.ord.ToType, IsClub C →
      ∀ f : Finset C → η.ord.ToType,
        (∀ s : Finset C, (∀ x ∈ s, (0 : Ordinal) < (x.val : Ordinal)) →
          ∀ x ∈ s, f s < x.val) →
        ∃ e : β.ToType ↪o C, Homogeneous f e

/-- The least cardinal carrying the ordinary ω relation for α colors is club-Erdős.
If the two-color relation is realized at all, the proposed generalization already
fails for the successor ordinal ω+1 with two colors. -/
theorem main :
    (∀ α η : Cardinal.{u}, 2 ≤ α →
      IsLeast {κ : Cardinal.{u} | Arrow κ.ord Ordinal.omega0 α} η →
      α < η ∧ ClubErdos η Ordinal.omega0) ∧
    ((∃ κ : Cardinal.{u}, Arrow κ.ord Ordinal.omega0 2) →
      ∃ ζ : Ordinal.{u}, Arrow ζ (Ordinal.omega0 + 1) 2 ∧
        ¬ ∃ η : Cardinal.{u}, 2 < η ∧ η.ord ≤ ζ ∧ ClubErdos η (Ordinal.omega0 + 1)) := by
  sorry

end OMA.S_mo_425717
