import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent

/-!
# Growth between nearby radii in a group that is not virtually nilpotent

Source: Corentin B, MathOverflow question 499515, https://mathoverflow.net/questions/499515.
Credit: @francescog91

We use the word-ball convention that the symmetric generating set contains the
identity. For a nonintegral radius, the word ball is taken at its floor.
-/

namespace OMA.S_mo_499515

open scoped Pointwise

universe u

theorem main :
    ∀ (G : Type u) [Group G] [DecidableEq G],
      (¬ ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H) →
      ∀ (S : Finset G), 1 ∈ S → (∀ g ∈ S, g⁻¹ ∈ S) →
        Subgroup.closure (S : Set G) = ⊤ →
        ∀ (K ε : ℝ), 1 ≤ K → 0 < ε →
          ∃ n₀ : ℕ, ∀ n ≥ n₀,
            K * ((S ^ n).card : ℝ) ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ) := by
  sorry

end OMA.S_mo_499515
