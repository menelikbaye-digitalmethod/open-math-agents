import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1

-- Reduction Erdos564.erdos_564.R1.H1.R1.H2.R1 of step Erdos564.erdos_564.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` 3-to-4-Color Hypergraph Ramsey Reduction of Erdős Problem 564 (`R1.H1.R1.H2.R1`)

Reduces the 3rd-level 3-uniform hypergraph Ramsey transfer subgoal
`OMA.R_Erdos564_erdos_564_R1_H1_R1.H2` completely out of `d : ℝ`, `ℝ`, and `Filter.atTop`
into the pure natural-number condition: there exist `D, K : ℕ` (`1 ≤ D`) such that for all
`k ≥ K` and all `m : ℕ`, whenever every 3-coloring of `Fin m` triples yields a monochromatic
`k`-set, there exists `r : ℕ` with `k ≤ D * r` such that every 4-coloring yields a
monochromatic `r`-set.
-/

namespace OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1

open Filter

def H1 : Prop :=
  (∃ D K : ℕ, 1 ≤ D ∧ ∀ k : ℕ, K ≤ k → ∀ m : ℕ,
    (∀ f : Finset (Fin m) → Fin 3, ∃ S : Finset (Fin m), S.card = k ∧
      ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∃ r : ℕ, k ≤ D * r ∧
      ∀ g : Finset (Fin m) → Fin 4, ∃ S : Finset (Fin m), S.card = r ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → g e = b) →
  (
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      (∀ f : Finset (Fin m) → Fin 3, ∃ S : Finset (Fin m), S.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
      ∃ r : ℕ, d * k ≤ r ∧
        ∀ g : Finset (Fin m) → Fin 4, ∃ S : Finset (Fin m), S.card = r ∧
          ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → g e = b
  )

def H2 : Prop :=
  ∃ D K : ℕ, 1 ≤ D ∧ ∀ k : ℕ, K ≤ k → ∀ m : ℕ,
    (∀ f : Finset (Fin m) → Fin 3, ∃ S : Finset (Fin m), S.card = k ∧
      ∃ b : Fin 3, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∃ r : ℕ, k ≤ D * r ∧
      ∀ g : Finset (Fin m) → Fin 4, ∃ S : Finset (Fin m), S.card = r ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → g e = b

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1
