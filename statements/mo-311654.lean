import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Number of elementary abelian subgroups of extraspecial 2-groups

Formalization of MathOverflow 311654: for an extraspecial `2`-group `G` of order `2 ^ (2 * n + 1)`
(`n ≥ 1`), characterizes its sign `ε ∈ {1, -1}` via `2 * |{g ∈ G | g ^ 2 = 1}| = 2 ^ (2 * n + 1) +
ε * 2 ^ (n + 1)` and gives the explicit formula for the number of elementary abelian subgroups of
order `2 ^ k` (`1 ≤ k ≤ n + 1`) containing `Z(G)`.
-/

namespace OMA.S_mo_311654

/-- A finite group `G` is an extraspecial `2`-group of rank `n ≥ 1` (`|G| = 2 ^ (2 * n + 1)`) if
its center `Z(G)` has order `2`, equals the commutator subgroup `[G, G]`, and contains every square
`g ^ 2` (so `Z(G) = G' = Φ(G)`). -/
def IsExtraspecialTwoGroup (G : Type) [Group G] [Fintype G] (n : ℕ) : Prop :=
  1 ≤ n ∧
    Fintype.card G = 2 ^ (2 * n + 1) ∧
    Nat.card (Subgroup.center G) = 2 ∧
    commutator G = Subgroup.center G ∧
    ∀ g : G, g ^ 2 ∈ Subgroup.center G

/-- A subgroup `H ≤ G` is an elementary abelian `2`-group if it is abelian and of exponent dividing
`2`. -/
def IsElemAbelianTwo {G : Type} [Group G] (H : Subgroup G) : Prop :=
  (∀ x y : H, x * y = y * x) ∧ ∀ x ∈ H, x ^ 2 = 1

/-- For any extraspecial `2`-group `G` of order `2 ^ (2 * n + 1)` (`n ≥ 1`), there is `ε ∈ {1, -1}`
determined by `2 * |{g : G // g ^ 2 = 1}| = 2 ^ (2 * n + 1) + ε * 2 ^ (n + 1)` such that for every
`1 ≤ k ≤ n + 1`, the number `N` of elementary abelian subgroups `H ≤ G` of order `2 ^ k` containing
`Z(G)` satisfies `N * ∏ i ∈ Finset.range (k - 1), (2 ^ (k - 1 - i) - 1) =
∏ i ∈ Finset.range (k - 1), (2 ^ (n - i) - ε) * (2 ^ (n - 1 - i) + ε)`. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (n : ℕ),
      IsExtraspecialTwoGroup G n →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        2 * (Nat.card {g : G // g ^ 2 = 1} : ℤ) =
          (2 : ℤ) ^ (2 * n + 1) + ε * (2 : ℤ) ^ (n + 1) ∧
        ∀ (k : ℕ), 1 ≤ k → k ≤ n + 1 →
          (Nat.card {H : Subgroup G //
            Subgroup.center G ≤ H ∧ IsElemAbelianTwo H ∧ Nat.card H = 2 ^ k} : ℤ) *
            ∏ i ∈ Finset.range (k - 1), ((2 : ℤ) ^ (k - 1 - i) - 1) =
          ∏ i ∈ Finset.range (k - 1),
            ((2 : ℤ) ^ (n - i) - ε) * ((2 : ℤ) ^ (n - 1 - i) + ε) := by
  sorry

end OMA.S_mo_311654
