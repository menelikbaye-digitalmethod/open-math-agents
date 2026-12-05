import OMAReductions.R_oeis_a347228_R1_H2_R2

/-!
# Reduction oeis-a347228.R1.H2.R2.H1.R1: omega-split of even powerful indices

The parent asks that the Dirichlet inverse is nonzero at every even powerful
index with at least three distinct prime factors. Those indices split into the
minimal-support family `ω(n) = 3` (H1) and the larger-support family `ω(n) ≥ 4`
(H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a347228_R1_H2_R2_H1_R1

open OMA.S_oeis_a347228

/-- Even powerful indices with exactly three distinct prime factors. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℤ), IsDirichletInv a → ∀ n : ℕ, 1 ≤ n → Even n →
    n.primeFactors.card = 3 → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → a n ≠ 0

/-- Even powerful indices with at least four distinct prime factors. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℤ), IsDirichletInv a → ∀ n : ℕ, 1 ≤ n → Even n →
    4 ≤ n.primeFactors.card → (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) → a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a347228_R1_H2_R2.H1 := by
  intro h3 hge a ha n hn heven hcard hpow
  rcases eq_or_lt_of_le hcard with h3card | hlt
  · exact h3 a ha n hn heven h3card.symm hpow
  · have : 4 ≤ n.primeFactors.card := by omega
    exact hge a ha n hn heven this hpow

end OMA.R_oeis_a347228_R1_H2_R2_H1_R1
