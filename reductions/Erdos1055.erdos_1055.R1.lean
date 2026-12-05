import FormalConjectures.ErdosProblems.«1055»

/-! Reduction of Erdős Problem 1055 by same-class amplification.  H1 is the seed core: every
class contains at least one prime.  H2 is the arithmetic amplification core: every prime in a
fixed class can be replaced by a strictly larger prime in the same class.  H3 is the pure
order/set-theoretic unfolding step from seeds and strict amplification to infinite class sets. -/

namespace OMA.R_Erdos1055_erdos_1055_R1

/-- Seed core: every class contains at least one prime. -/
def H1 : Prop :=
  ∀ r : ℕ+, ∃ p : ℕ, p.Prime ∧ Erdos1055.IsOfClass r p

/-- Amplification core: every prime of class `r` has a strictly larger successor prime of the
same class. -/
def H2 : Prop :=
  ∀ r : ℕ+, ∀ p : ℕ, p.Prime ∧ Erdos1055.IsOfClass r p →
    ∃ q : ℕ, p < q ∧ q.Prime ∧ Erdos1055.IsOfClass r q

/-- Unfolding bridge: seeds and strict same-class amplification imply that every class contains
infinitely many primes. -/
def H3 : Prop :=
  (∀ r : ℕ+, ∃ p : ℕ, p.Prime ∧ Erdos1055.IsOfClass r p) →
  (∀ r : ℕ+, ∀ p : ℕ, p.Prime ∧ Erdos1055.IsOfClass r p →
    ∃ q : ℕ, p < q ∧ q.Prime ∧ Erdos1055.IsOfClass r q) →
  ∀ r : ℕ+, {p : ℕ | p.Prime ∧ Erdos1055.IsOfClass r p}.Infinite

theorem main : H1 → H2 → H3 → type_of% @Erdos1055.erdos_1055 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1055_erdos_1055_R1
