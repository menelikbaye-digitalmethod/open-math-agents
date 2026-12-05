import FormalConjectures.ErdosProblems.«1065»

/-! Reduction R2 of Erdős Problem 1065(ii), complementary to the smooth-quotient structural
reduction R1.  H1 supplies a seed prime of the required form, H2 is the strict
successor/amplification core within the same representation class, and H3 is the pure
order-theoretic iteration principle producing an infinite set. -/

namespace OMA.R_Erdos1065_erdos_1065_parts_ii_R2

/-- Seed core: at least one prime has the form `2^k 3^l q + 1` with `q` prime. -/
def H1 : Prop :=
  ∃ p : ℕ, p ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1}

/-- Amplification core: every prime of the required form has a strictly larger successor of the
same form. -/
def H2 : Prop :=
  ∀ p : ℕ, p ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} →
    ∃ p' : ℕ, p' ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} ∧ p < p'

/-- Pure iteration principle: a seeded strictly extensible chain in this representation class yields
infinitely many distinct primes. -/
def H3 : Prop :=
  (∃ p : ℕ, p ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1}) →
  (∀ p : ℕ, p ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} →
    ∃ p' : ℕ, p' ∈ {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1} ∧ p < p') →
  Set.Infinite {p | ∃ q k l, p.Prime ∧ q.Prime ∧ p = 2 ^ k * 3 ^ l * q + 1}

theorem main : H1 → H2 → H3 → type_of% @Erdos1065.erdos_1065.parts.ii := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1065_erdos_1065_parts_ii_R2
