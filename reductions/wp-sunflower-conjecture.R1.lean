import OMAStatements.S_wp_sunflower_conjecture

-- Reduction wp-sunflower-conjecture.R1 of step wp-sunflower-conjecture
-- Credit: @Oceanswave

/-!
# Base-Case Elimination and Ground-Set Compression for the Sunflower Conjecture

Applies two structural reductions to the Erdős–Rado sunflower conjecture:
1. Discharges the trivial uniformity cases `k = 0` (at most one empty set) and `k = 1`
   (any `r` distinct singletons form a sunflower with empty core `∅`), reducing to `2 ≤ k`.
2. Compresses the ambient ground set `Fin n` to the exact union `U = F.biUnion id` of cardinality
   `m ≥ 1` via an equivalence `{x : Fin n // x ∈ U} ≃ Fin m`, reducing to ground-set-covering
   uniform families `F.biUnion id = Finset.univ` (hence `m ≤ k * F.card`).
-/

namespace OMA.R_wp_sunflower_conjecture_R1

def H1 : Prop :=
  (∀ r : ℕ, 2 < r → ∃ C : ℕ, ∀ k m : ℕ, 2 ≤ k → 1 ≤ m →
    ∀ F : Finset (Finset (Fin m)),
      (∀ A ∈ F, A.card = k) → F.biUnion id = Finset.univ → C ^ k < F.card →
        ∃ G : Finset (Finset (Fin m)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin m), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y) →
  (∀ r : ℕ, 2 < r → ∃ C : ℕ, ∀ k n : ℕ, ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
        ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y)

def H2 : Prop :=
  ∀ r : ℕ, 2 < r → ∃ C : ℕ, ∀ k m : ℕ, 2 ≤ k → 1 ≤ m →
    ∀ F : Finset (Finset (Fin m)),
      (∀ A ∈ F, A.card = k) → F.biUnion id = Finset.univ → C ^ k < F.card →
        ∃ G : Finset (Finset (Fin m)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin m), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

theorem main : H1 → H2 → type_of% @OMA.S_wp_sunflower_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_sunflower_conjecture_R1
