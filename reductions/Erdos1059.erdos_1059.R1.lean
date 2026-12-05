import FormalConjectures.ErdosProblems.«1059»

open scoped Nat

namespace OMA.R_Erdos1059_erdos_1059_R1

/-- Noting `0! = 1!` to restrict to `k ≥ 1`, unpacking `Nat.Composite` into nontrivial integer
factorizations `a * b = p - k!` (`a, b ≥ 2`), and replacing `Set.Infinite` with unboundedness
eliminates `AllFactorialSubtractionsComposite`, `factorialsLessThanN`, `IsFactorial`,
`Nat.Composite`, and `Set.Infinite`. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
      ∀ k : ℕ, 1 ≤ k → k ! < p → ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = p - k !) →
  Set.Infinite {p | p.Prime ∧ Erdos1059.AllFactorialSubtractionsComposite p}

/-- For every `N`, there exists a prime `p ≥ N` such that for every `k ≥ 1` with `k! < p`,
`p - k!` factors as `a * b` with `2 ≤ a` and `2 ≤ b`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ! < p → ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = p - k !

theorem main : H1 → H2 → type_of% @Erdos1059.erdos_1059 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1059_erdos_1059_R1
