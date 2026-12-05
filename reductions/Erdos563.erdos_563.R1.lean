import FormalConjectures.ErdosProblems.«563»

-- Reduction Erdos563.erdos_563.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos563_erdos_563_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ (m : ℕ) (G : SimpleGraph (Fin n)), (m : ℝ) ≤ (c + ε) * Real.log n ∧
        ∀ X : Finset (Fin n), m ≤ X.card →
          α * ((X.card * (X.card - 1) : ℕ) : ℝ) <
            (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ∧
          (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) <
            (1 - α) * ((X.card * (X.card - 1) : ℕ) : ℝ)) ∧
      (∀ (m : ℕ) (G : SimpleGraph (Fin n)), (m : ℝ) < (c - ε) * Real.log n →
        ∃ X : Finset (Fin n), m ≤ X.card ∧
          ((((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ≤
            α * ((X.card * (X.card - 1) : ℕ) : ℝ) ∨
          (1 - α) * ((X.card * (X.card - 1) : ℕ) : ℝ) ≤
            (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ)))
  ) →
  ∀ (α : ℝ), 0 ≤ α → α < 1 / 2 →
    ∃ (c : ℝ), 0 < c ∧
      Tendsto (fun n : ℕ => (Erdos563.F n α : ℝ) / Real.log n) atTop (nhds c)

def H2 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ (m : ℕ) (G : SimpleGraph (Fin n)), (m : ℝ) ≤ (c + ε) * Real.log n ∧
        ∀ X : Finset (Fin n), m ≤ X.card →
          α * ((X.card * (X.card - 1) : ℕ) : ℝ) <
            (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ∧
          (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) <
            (1 - α) * ((X.card * (X.card - 1) : ℕ) : ℝ)) ∧
      (∀ (m : ℕ) (G : SimpleGraph (Fin n)), (m : ℝ) < (c - ε) * Real.log n →
        ∃ X : Finset (Fin n), m ≤ X.card ∧
          ((((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ≤
            α * ((X.card * (X.card - 1) : ℕ) : ℝ) ∨
          (1 - α) * ((X.card * (X.card - 1) : ℕ) : ℝ) ≤
            (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ)))

theorem main : H1 → H2 → type_of% @Erdos563.erdos_563 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos563_erdos_563_R1
