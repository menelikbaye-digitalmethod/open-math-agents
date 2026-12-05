import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Fin

/-!
# Linear clique bounds for the coordinate product of differences

Source: https://mathoverflow.net/questions/496608. The proposed qualitative
linear bound is stated with an absolute constant, not a numeric reading of
the heuristic “approximately 2n”. Sufficiently large positive characteristic
is allowed to depend on the dimension.
Credit: @OriRune
-/

namespace OMA.S_mo_496608

open scoped BigOperators

def UnitDifferences {K : Type} [Field K] {n : ℕ}
    (S : Finset (Fin n → K)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    (∏ i : Fin n, (x i - y i)) = 1 ∨ (∏ i : Fin n, (x i - y i)) = -1

theorem main :
    ∃ C : ℕ, 0 < C ∧
      ∀ n : ℕ, 0 < n → ∃ p₀ : ℕ,
        ∀ (K : Type) [Field K], ringChar K = 0 ∨ p₀ < ringChar K →
          ∀ S : Finset (Fin n → K), UnitDifferences S → S.card ≤ C * n := by
  sorry

end OMA.S_mo_496608
