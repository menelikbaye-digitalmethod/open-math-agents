import FormalConjectures.ErdosProblems.«972»

namespace OMA.R_Erdos972_erdos_972_R1

/-- Unpacking `Irrational α`, `Nat.floor (α * p)`, `Erdos972.primeSet`, and `Set.Infinite`
into explicit prime interval inequalities `q ≤ α * p < q + 1` eliminates `primeSet`,
`Nat.floor`, `Irrational`, and `Set.Infinite`. -/
def H1 : Prop :=
  (∀ α : ℝ, 1 < α → (∀ (a : ℤ) (b : ℕ), 1 ≤ b → α * (b : ℝ) ≠ (a : ℝ)) →
      ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
        ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ α * (p : ℝ) ∧ α * (p : ℝ) < (q : ℝ) + 1) →
  ∀ α > 1, Irrational α → (Erdos972.primeSet α).Infinite

/-- For every `α > 1` not of the form `a / b` (`a : ℤ, b ≥ 1`) and every `N`, there exist primes
`p ≥ N` and `q` satisfying `q ≤ α * p < q + 1`. -/
def H2 : Prop :=
  ∀ α : ℝ, 1 < α → (∀ (a : ℤ) (b : ℕ), 1 ≤ b → α * (b : ℝ) ≠ (a : ℝ)) →
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
      ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ α * (p : ℝ) ∧ α * (p : ℝ) < (q : ℝ) + 1

theorem main : H1 → H2 → type_of% @Erdos972.erdos_972 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos972_erdos_972_R1
