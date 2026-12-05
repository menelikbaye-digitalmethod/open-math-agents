import Mathlib

namespace OMA.S_mo_383767

/-- A group's derived series stabilizes at step m if the next term equals
the current term. The stable term may be nontrivial. -/
def StabilizesAt (G : Type) [Group G] (m : ℕ) : Prop :=
  derivedSeries G (m + 1) = derivedSeries G m

/-- MathOverflow 383767, first question. If the derived series of a finitely
generated subgroup of GL(n,K) stabilizes, is its first stabilization step
bounded in terms of n alone? -/
theorem main :
    ∀ n : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K],
      ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K),
        Group.FG G → (∃ m : ℕ, StabilizesAt G m) →
          ∃ m ≤ B, StabilizesAt G m := by
  sorry

end OMA.S_mo_383767
