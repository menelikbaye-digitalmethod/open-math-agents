import Mathlib

/-!
# A uniform non-exhaustive certificate that a packing is not optimal

Source: https://mathoverflow.net/questions/139918
Credit: @jaredwilder

READING CHOICES:
- The asker requests a non-exhaustive method for proving a given packing
  is not optimal, across spaces with different metrics.
- We state a general finite-space certificate in terms of an arbitrary
  reflexive symmetric conflict relation R; metric ball packings instantiate it.
- A packing means no two distinct selected points are in conflict.
- Each selected point forbids at most B points, including itself.
- If the selected neighborhoods cannot cover the finite ground set,
  a new compatible point exists, producing a strictly larger packing.
- The inequality |S|*B < |X| is a sufficient condition, not a necessary
  characterization of nonoptimality and not a claim of packing optimality.
- This supplies a broad constructive combinatorial non-exhaustive technique,
  rather than a classification of all techniques.
-/

namespace OMA.S_mo_139918

universe u

def IsPacking {X : Type u} (R : X → X → Prop) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R x y

noncomputable def forbidden {X : Type u} [Fintype X]
    (R : X → X → Prop) (x : X) : Finset X := by
  classical
  exact Finset.univ.filter (R x)

theorem main :
  ∀ (X : Type u) [Fintype X] (R : X → X → Prop)
      (S : Finset X) (B : ℕ),
    (∀ x : X, R x x) →
    (∀ x y : X, R x y → R y x) →
    IsPacking R S →
    (∀ x ∈ S, (forbidden R x).card ≤ B) →
    S.card * B < Fintype.card X →
      ∃ T : Finset X,
        S ⊆ T ∧ IsPacking R T ∧ S.card < T.card := by
  sorry

end OMA.S_mo_139918
