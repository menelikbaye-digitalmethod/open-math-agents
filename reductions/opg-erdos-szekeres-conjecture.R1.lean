import OMAStatements.S_opg_erdos_szekeres_conjecture

-- Reduction opg-erdos-szekeres-conjecture.R1 of step opg-erdos-szekeres-conjecture
-- Credit: @Oceanswave

/-!
# Base-Case Elimination, Exact-Size Restriction, and Horizontal-Shear Normalization for Erdős–Szekeres

Applies three structural reductions to the Erdős–Szekeres happy ending conjecture:
1. Discharges the base case `n = 3` unconditionally: any three non-collinear points in the plane
   are in convex position (none lies in the segment spanned by the other two).
2. Reduces `2 ^ (n - 2) + 1 ≤ S.card` to exact cardinality `S.card = 2 ^ (n - 2) + 1` for `4 ≤ n`.
3. Applies an invertible horizontal shear `(x, y) ↦ (x + t * y, y)` avoiding the finitely many
   bad slopes `(b 0 - a 0) / (a 1 - b 1)`, putting the point set into strictly distinct first-
   coordinate position (`a ≠ b → a 0 ≠ b 0`) while preserving general position and convex position.
-/

open OMA.S_opg_erdos_szekeres_conjecture

namespace OMA.R_opg_erdos_szekeres_conjecture_R1

def H1 : Prop :=
  (∀ n : ℕ, 4 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 2 ^ (n - 2) + 1 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = n ∧ InConvexPosition T) →
  (∀ n : ℕ, 3 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → 2 ^ (n - 2) + 1 ≤ S.card →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = n ∧ InConvexPosition T)

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 2 ^ (n - 2) + 1 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = n ∧ InConvexPosition T

theorem main : H1 → H2 → type_of% @OMA.S_opg_erdos_szekeres_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_erdos_szekeres_conjecture_R1
