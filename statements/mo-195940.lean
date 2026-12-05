import Mathlib

/-!
# Does binary uniformization of a ladder system uniformize its collapse maps?

Source: https://mathoverflow.net/questions/195940
Credit: @shingokmg

This states McKenney's weaker question in the edit. Fix one ladder system on a
stationary subset of the first uncountable ordinal. Each ladder is represented
by its increasing cofinal enumeration; its collapse map sends the `n`-th
point to `n`. Since the enumeration is injective, agreement for all sufficiently
large indices is equivalent to agreement on a cofinite subset of the ladder.
-/

namespace OMA.S_mo_195940

universe u

abbrev OmegaOne := Set.Iio ((Cardinal.aleph 1).ord : Ordinal.{u})

/-- The sequence is strictly increasing, lies below its index, and is cofinal there.
These conditions already force the index to be a nonzero limit ordinal. -/
def IsLadderSystem {S : Set OmegaOne.{u}} (ladder : S → ℕ → OmegaOne.{u}) : Prop :=
  ∀ a : S,
    StrictMono (ladder a) ∧
      (∀ n, ladder a n < a.val) ∧
      (∀ b : OmegaOne.{u}, b < a.val → ∃ n, b ≤ ladder a n)

def HasUniformization {S : Set OmegaOne.{u}} (ladder : S → ℕ → OmegaOne.{u})
    (Color : Type*) : Prop :=
  ∀ color : S → ℕ → Color,
    ∃ F : OmegaOne.{u} → Color,
      ∀ a : S, ∃ N : ℕ, ∀ n ≥ N, F (ladder a n) = color a n

theorem main : ∀ (S : Set OmegaOne.{u}) (ladder : S → ℕ → OmegaOne.{u}),
    IsStationary S → IsLadderSystem ladder → HasUniformization ladder (Fin 2) →
      ∃ F : OmegaOne.{u} → ℕ, ∀ a : S, ∃ N : ℕ, ∀ n ≥ N, F (ladder a n) = n := by
  sorry

end OMA.S_mo_195940
