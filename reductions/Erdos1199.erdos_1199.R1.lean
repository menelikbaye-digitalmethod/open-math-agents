import FormalConjectures.ErdosProblems.«1199»

open scoped Pointwise

namespace OMA.R_Erdos1199_erdos_1199_R1

/-- Encoding a `Fin 2` coloring as a Boolean map `c : ℕ → Bool`, parameterizing infinite sets
via strictly increasing sequences `a : ℕ → ℕ`, and using addition commutativity to restrict to
ordered index pairs `i ≤ j` eliminates `Fin 2`, `Set.Infinite`, and `Pointwise` `A + A`. -/
def H1 : Prop :=
  (∀ c : ℕ → Bool, ∃ (a : ℕ → ℕ) (b : Bool),
      (∀ i : ℕ, a i < a (i + 1)) ∧ ∀ i j : ℕ, i ≤ j → c (a i + a j) = b) →
  ∀ (color : ℕ → Fin 2), ∃ (A : Set ℕ),
    A.Infinite ∧ ∀ n ∈ (A + A), ∀ m ∈ (A + A), color n = color m

/-- Every 2-coloring `c : ℕ → Bool` of `ℕ` admits a strictly increasing sequence `a : ℕ → ℕ`
such that all pairwise sums `a i + a j` (`i ≤ j`) have the same color `b`. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, ∃ (a : ℕ → ℕ) (b : Bool),
    (∀ i : ℕ, a i < a (i + 1)) ∧ ∀ i j : ℕ, i ≤ j → c (a i + a j) = b

theorem main : H1 → H2 → type_of% @Erdos1199.erdos_1199 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1199_erdos_1199_R1
