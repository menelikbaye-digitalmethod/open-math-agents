import OMAReductions.R_mo_350448_R1

-- Reduction mo-350448.R1.H1.R1 of step mo-350448.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Squared Lower-Bound Reduction for Abelian Sidon Sets (`mo-350448`)

Eliminates `ℝ`, `c > 0`, and `Real.sqrt` completely from `OMA.R_mo_350448_R1.H1`, reducing the
square-root lower bound `c * Real.sqrt (Fintype.card G) ≤ Sid G` for finite abelian groups
equivalently to the pure natural-number bound `Fintype.card G ≤ k * Sid G ^ 2`.
-/

namespace OMA.R_mo_350448_R1_H1_R1

open OMA.S_mo_350448

def H1 : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ ∀ (G : Type) [Group G] [Fintype G],
    (∀ x y : G, x * y = y * x) → Fintype.card G ≤ k * Sid G ^ 2) →
  (∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [Group G] [Fintype G],
    (∀ x y : G, x * y = y * x) → c * Real.sqrt (Fintype.card G) ≤ (Sid G : ℝ))

def H2 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ (G : Type) [Group G] [Fintype G],
    (∀ x y : G, x * y = y * x) → Fintype.card G ≤ k * Sid G ^ 2

theorem main : H1 → H2 → OMA.R_mo_350448_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_mo_350448_R1_H1_R1
