import FormalConjectures.Wikipedia.AmicableNumbers
-- Credit: @LordMike
-- H1, H2 and main are copied word for word from the merged reduction Erdos830.erdos_830.parts.i.R1
-- by @Oceanswave; H1 has a merged proof (Erdos830.erdos_830.parts.i.R1.H1, by @ehsanmok).

/-!
# Infinitely many amicable pairs, via period-2 orbits of the aliquot map

`AmicableNumbers.infinitely_many_amicable` is stated as `type_of% Erdos830.erdos_830.parts.i`,
so it is the same statement as Erdős Problem 830(i). The merged reduction
`Erdos830.erdos_830.parts.i.R1` applies to it unchanged:
* `H1` (merged proof): unbounded period-2 orbits of `s(n) = ∑ d ∈ n.properDivisors, d` give
  infinitely many amicable pairs, using `σ 1 n = s(n) + n`.
* `H2` (open, the classical question): for every `N` there is `a ≥ max N 1` with `s(a) ≠ a` and
  `s(s(a)) = a`.

This is a restatement of the twin row, not new progress: `H2` is shared word for word with the
open `Erdos830.erdos_830.parts.i.R1.H2`, so a proof of either closes both.
-/

namespace OMA.R_AmicableNumbers_infinitely_many_amicable_R1

/-- Unbounded period-2 orbits of the proper-divisor sum give infinitely many amicable pairs. -/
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

theorem main : H1 → H2 → type_of% @AmicableNumbers.infinitely_many_amicable :=
  fun h1 h2 => h1 h2

end OMA.R_AmicableNumbers_infinitely_many_amicable_R1
