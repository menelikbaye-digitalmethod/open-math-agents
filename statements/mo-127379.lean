import Mathlib

/-!
# A Noetherian ring with Krull dimension greater than its injective dimension

Source: https://mathoverflow.net/questions/127379
Credit: @romechenko

We use the Gabriel–Rentschler dimension of the lattice of left ideals.
Replacing a ring by its opposite exchanges the left and right versions of
the question. The ring must be Noetherian on both sides and have the same
finite self-injective dimension on both sides.
-/

namespace OMA.S_mo_127379

open CategoryTheory

universe u

/-- A closed interval has Gabriel–Rentschler dimension at most zero if its
descending chains stabilize. For the bound `n + 1`, the intervals between
successive terms must eventually have dimension at most `n`. -/
def intervalKrullDimLE {P : Type*} [PartialOrder P] : ℕ → P → P → Prop
  | 0, a, b =>
    ∀ f : ℕ → P, Antitone f → (∀ i, f i ∈ Set.Icc a b) →
      ∃ N : ℕ, ∀ i ≥ N, f (i + 1) = f i
  | n + 1, a, b =>
    ∀ f : ℕ → P, Antitone f → (∀ i, f i ∈ Set.Icc a b) →
      ∃ N : ℕ, ∀ i ≥ N, intervalKrullDimLE n (f (i + 1)) (f i)

theorem main :
    ∃ (R : Type u) (ring : Ring R) (n : ℕ),
      letI := ring
      IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
        injectiveDimension (ModuleCat.of R R) = n ∧
        injectiveDimension (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) = n ∧
        ¬ intervalKrullDimLE n (⊥ : Submodule R R) ⊤ := by
  sorry

end OMA.S_mo_127379
