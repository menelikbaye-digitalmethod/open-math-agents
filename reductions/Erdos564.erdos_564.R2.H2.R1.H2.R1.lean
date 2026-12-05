import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1

-- Reduction Erdos564.erdos_564.R2.H2.R1.H2.R1 of step Erdos564.erdos_564.R2.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` 3-to-4-Color Ramsey Clique-Size Reduction of Erdős Problem 564 (`R2.H2.R1.H2.R1`)

Reduces the 3rd-level 3-uniform hypergraph Ramsey comparison `OMA.R_Erdos564_erdos_564_R2_H2_R1.H2`
completely out of `c : ℝ`, `ℝ`, and `Filter.atTop` into the pure natural-number linear factor
condition `∃ C K : ℕ, 1 ≤ C ∧ ∀ k ≥ K, ... ∃ l : ℕ, k ≤ C * l ∧ ...`.
-/

namespace OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1

open Filter Combinatorics

def H1 : Prop :=
  (∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k → ∀ m : ℕ,
    (∀ f : Finset (Fin m) → Fin 3,
      ∃ S : Finset (Fin m), S.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∃ l : ℕ, k ≤ C * l ∧
      ∀ f : Finset (Fin m) → Fin 4,
        ∃ S : Finset (Fin m), l ≤ S.card ∧
          ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
  (
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      (∀ f : Finset (Fin m) → Fin 3,
        ∃ S : Finset (Fin m), S.card = k ∧
          ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
      ∃ l : ℕ, c * k ≤ l ∧
        ∀ f : Finset (Fin m) → Fin 4,
          ∃ S : Finset (Fin m), l ≤ S.card ∧
            ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b
  )

def H2 : Prop :=
  ∃ C K : ℕ, 1 ≤ C ∧ ∀ k : ℕ, K ≤ k → ∀ m : ℕ,
    (∀ f : Finset (Fin m) → Fin 3,
      ∃ S : Finset (Fin m), S.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∃ l : ℕ, k ≤ C * l ∧
      ∀ f : Finset (Fin m) → Fin 4,
        ∃ S : Finset (Fin m), l ≤ S.card ∧
          ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R1
