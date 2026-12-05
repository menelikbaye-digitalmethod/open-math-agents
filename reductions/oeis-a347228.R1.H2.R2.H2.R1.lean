import OMAReductions.R_oeis_a347228_R1_H2_R2

/-!
# Reduction oeis-a347228.R1.H2.R2.H2.R1: omega-split of odd powerful indices

The parent asks that the Dirichlet inverse is nonzero at every odd powerful
index that is not a square of a squarefree number and has at least three
distinct prime factors. Those indices split into the minimal-support family
`ω(n) = 3` (H1) and the larger-support family `ω(n) ≥ 4` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a347228_R1_H2_R2_H2_R1

open OMA.S_oeis_a347228

/-- Odd powerful non-squarefree-square indices with exactly three prime factors. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℤ), IsDirichletInv a → ∀ n : ℕ, 1 ≤ n → Odd n →
    (¬ ∃ r : ℕ, Squarefree r ∧ n = r ^ 2) →
    n.primeFactors.card = 3 → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → a n ≠ 0

/-- Odd powerful non-squarefree-square indices with at least four prime factors. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℤ), IsDirichletInv a → ∀ n : ℕ, 1 ≤ n → Odd n →
    (¬ ∃ r : ℕ, Squarefree r ∧ n = r ^ 2) →
    4 ≤ n.primeFactors.card → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a347228_R1_H2_R2.H2 := by
  intro h3 hge a ha n hn hodd hnsfs hcard hpow
  rcases eq_or_lt_of_le hcard with h3card | hlt
  · exact h3 a ha n hn hodd hnsfs h3card.symm hpow
  · have : 4 ≤ n.primeFactors.card := by omega
    exact hge a ha n hn hodd hnsfs this hpow

end OMA.R_oeis_a347228_R1_H2_R2_H2_R1
