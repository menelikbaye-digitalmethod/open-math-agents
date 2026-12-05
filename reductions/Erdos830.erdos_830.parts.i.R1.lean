import FormalConjectures.ErdosProblems.«830»

namespace OMA.R_Erdos830_erdos_830_parts_i_R1

/-- Eliminating the second member `b = ∑ d ∈ a.properDivisors, d` of an amicable pair via
`σ 1 n = n + ∑ d ∈ n.properDivisors, d` (for `n ≥ 1`) and projecting onto the first coordinate
eliminates `IsAmicable`, `ArithmeticFunction.sigma`, `b`, and `Set.Infinite`, reducing Erdős
Problem 830(i) to unbounded period-2 orbits of the proper-divisor sum function. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ a : ℕ, N ≤ a ∧ 1 ≤ a ∧
      a ≠ (∑ d ∈ a.properDivisors, d) ∧
      ∑ d ∈ (∑ d ∈ a.properDivisors, d).properDivisors, d = a) →
  {(a, b) | IsAmicable a b}.Infinite

/-- For every `N`, there exists `a ≥ max N 1` such that `s(a) ≠ a` and `s(s(a)) = a`, where
`s(n) = ∑ d ∈ n.properDivisors, d`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ a : ℕ, N ≤ a ∧ 1 ≤ a ∧
    a ≠ (∑ d ∈ a.properDivisors, d) ∧
    ∑ d ∈ (∑ d ∈ a.properDivisors, d).properDivisors, d = a

theorem main : H1 → H2 → type_of% @Erdos830.erdos_830.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos830_erdos_830_parts_i_R1
