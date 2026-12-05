import FormalConjectures.ErdosProblems.«1159»

-- Reduction Erdos1159.erdos_1159.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos1159_erdos_1159_R1

open Configuration
open scoped Classical

def H1 : Prop :=
  (
  ∃ C : ℕ, 1 < C ∧
    ∀ (q : ℕ), 2 ≤ q →
      ∀ inc : Fin (q ^ 2 + q + 1) → Fin (q ^ 2 + q + 1) → Prop,
        (∀ l, (Finset.univ.filter fun p => inc p l).card = q + 1) →
        (∀ p, (Finset.univ.filter fun l => inc p l).card = q + 1) →
        (∀ p₁ p₂, p₁ ≠ p₂ → ∃! l, inc p₁ l ∧ inc p₂ l) →
        (∀ l₁ l₂, l₁ ≠ l₂ → ∃! p, inc p l₁ ∧ inc p l₂) →
        ∃ S : Finset (Fin (q ^ 2 + q + 1)), ∀ l,
          1 ≤ (S.filter fun p => inc p l).card ∧ (S.filter fun p => inc p l).card ≤ C
  ) →
  ∃ C : ℕ, 1 < C ∧
    ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C

def H2 : Prop :=
  ∃ C : ℕ, 1 < C ∧
    ∀ (q : ℕ), 2 ≤ q →
      ∀ inc : Fin (q ^ 2 + q + 1) → Fin (q ^ 2 + q + 1) → Prop,
        (∀ l, (Finset.univ.filter fun p => inc p l).card = q + 1) →
        (∀ p, (Finset.univ.filter fun l => inc p l).card = q + 1) →
        (∀ p₁ p₂, p₁ ≠ p₂ → ∃! l, inc p₁ l ∧ inc p₂ l) →
        (∀ l₁ l₂, l₁ ≠ l₂ → ∃! p, inc p l₁ ∧ inc p l₂) →
        ∃ S : Finset (Fin (q ^ 2 + q + 1)), ∀ l,
          1 ≤ (S.filter fun p => inc p l).card ∧ (S.filter fun p => inc p l).card ≤ C

theorem main : H1 → H2 → type_of% @Erdos1159.erdos_1159 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1159_erdos_1159_R1
