import FormalConjectures.ErdosProblems.«1072»

/-! Reduction R2 of Erdős Problem 1072(i), complementary to the structural reduction R1.  H1
supplies a seed extremal prime, H2 is the strict successor/amplification core, and H3 is the pure
order-theoretic iteration principle producing infinitely many extremal primes. -/

namespace OMA.R_Erdos1072_erdos_1072_parts_i_R2

/-- Seed core: at least one prime satisfies the extremal identity `f(p) = p - 1`. -/
def H1 : Prop :=
  ∃ p : ℕ, p ∈ {p | p.Prime ∧ Erdos1072.f p = p - 1}

/-- Amplification core: every extremal prime has a strictly larger extremal prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p ∈ {p | p.Prime ∧ Erdos1072.f p = p - 1} →
    ∃ p' : ℕ, p' ∈ {p | p.Prime ∧ Erdos1072.f p = p - 1} ∧ p < p'

/-- Pure iteration principle: a seeded strictly extensible chain of extremal primes is infinite. -/
def H3 : Prop :=
  (∃ p : ℕ, p ∈ {p | p.Prime ∧ Erdos1072.f p = p - 1}) →
  (∀ p : ℕ, p ∈ {p | p.Prime ∧ Erdos1072.f p = p - 1} →
    ∃ p' : ℕ, p' ∈ {p | p.Prime ∧ Erdos1072.f p = p - 1} ∧ p < p') →
  Set.Infinite {p | p.Prime ∧ Erdos1072.f p = p - 1}

theorem main : H1 → H2 → H3 → type_of% @Erdos1072.erdos_1072.parts.i := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1072_erdos_1072_parts_i_R2
