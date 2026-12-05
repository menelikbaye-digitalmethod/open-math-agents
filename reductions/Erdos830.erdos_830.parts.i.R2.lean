import FormalConjectures.ErdosProblems.«830»

/-! Reduction R2 of Erdős Problem 830(i), complementary to the period-two-orbit structural
reduction R1.  H1 supplies a seed amicable pair, H2 is the strict amplification core measured by
the pair sum, and H3 is the pure order-theoretic iteration principle producing infinitely many
distinct amicable pairs. -/

namespace OMA.R_Erdos830_erdos_830_parts_i_R2

/-- Seed core: at least one amicable pair exists. -/
def H1 : Prop :=
  ∃ p : ℕ × ℕ, p ∈ {(a, b) | IsAmicable a b}

/-- Amplification core: every amicable pair has another amicable pair with strictly larger sum. -/
def H2 : Prop :=
  ∀ p : ℕ × ℕ, p ∈ {(a, b) | IsAmicable a b} →
    ∃ p' : ℕ × ℕ, p' ∈ {(a, b) | IsAmicable a b} ∧ p.1 + p.2 < p'.1 + p'.2

/-- Pure iteration principle: a seeded chain of amicable pairs with strictly increasing sums is
infinite. -/
def H3 : Prop :=
  (∃ p : ℕ × ℕ, p ∈ {(a, b) | IsAmicable a b}) →
  (∀ p : ℕ × ℕ, p ∈ {(a, b) | IsAmicable a b} →
    ∃ p' : ℕ × ℕ, p' ∈ {(a, b) | IsAmicable a b} ∧ p.1 + p.2 < p'.1 + p'.2) →
  {(a, b) | IsAmicable a b}.Infinite

theorem main : H1 → H2 → H3 → type_of% @Erdos830.erdos_830.parts.i := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos830_erdos_830_parts_i_R2
