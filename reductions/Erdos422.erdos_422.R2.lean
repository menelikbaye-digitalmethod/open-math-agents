import FormalConjectures.ErdosProblems.«422»

/-! Reduction R2 of Erdős Problem 422, complementary to the pure recurrence reduction R1.  H1
supplies a seed omitted value for every Hofstadter-Q sequence, H2 is the strict successor core
among omitted values, and H3 is the pure order-theoretic iteration principle yielding infinitely
many omissions. -/

namespace OMA.R_Erdos422_erdos_422_R2

/-- Seed core: every Hofstadter-Q sequence omits at least one positive integer. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ n : ℕ+, n ∈ {n | ∀ x, f x ≠ n}

/-- Amplification core: every omitted value has a strictly larger omitted value. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ n : ℕ+, n ∈ {n | ∀ x, f x ≠ n} →
      ∃ n' : ℕ+, n' ∈ {n | ∀ x, f x ≠ n} ∧ n < n'

/-- Pure iteration principle: a seeded strictly extensible chain of omitted positive integers is
infinite. -/
def H3 : Prop :=
  (∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ n : ℕ+, n ∈ {n | ∀ x, f x ≠ n}) →
  (∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ n : ℕ+, n ∈ {n | ∀ x, f x ≠ n} →
      ∃ n' : ℕ+, n' ∈ {n | ∀ x, f x ≠ n} ∧ n < n') →
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    Set.Infinite {n | ∀ x, f x ≠ n}

theorem main : H1 → H2 → H3 → type_of% @Erdos422.erdos_422 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos422_erdos_422_R2
