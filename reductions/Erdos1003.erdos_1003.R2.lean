import FormalConjectures.ErdosProblems.«1003»

/-! Reduction R2 of Erdős Problem 1003 by amplification.  H1 is a seed solution of
`φ n = φ (n + 1)`.  H2 is the arithmetic amplification core: from any solution produce a
strictly larger one.  H3 is the pure order/set-theoretic unfolding step turning a seed plus
strict amplification into an infinite solution set. -/

namespace OMA.R_Erdos1003_erdos_1003_R2

open scoped Nat

/-- Seed core: there is at least one consecutive equal-totient solution. -/
def H1 : Prop :=
  ∃ n : ℕ, φ n = φ (n + 1)

/-- Amplification core: every consecutive equal-totient solution can be amplified to a strictly
larger one. -/
def H2 : Prop :=
  ∀ n : ℕ, φ n = φ (n + 1) →
    ∃ m : ℕ, n < m ∧ φ m = φ (m + 1)

/-- Unfolding bridge: a seed solution together with strict amplification yields infinitely many
solutions. -/
def H3 : Prop :=
  (∃ n : ℕ, φ n = φ (n + 1)) →
  (∀ n : ℕ, φ n = φ (n + 1) →
    ∃ m : ℕ, n < m ∧ φ m = φ (m + 1)) →
  Set.Infinite {n : ℕ | φ n = φ (n + 1)}

theorem main : H1 → H2 → H3 → type_of% @Erdos1003.erdos_1003 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos1003_erdos_1003_R2
