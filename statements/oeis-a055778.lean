import Mathlib

/-!
# OEIS A055778: Number of 1's in the base-phi representation of n

Source: https://oeis.org/A055778
Credit: Sudharsan Rajendiran

A055778(n) is the number of 1's in the base-phi (Bergman) representation of n, i.e. the number of
powers of the golden ratio in the unique way of writing n as a finite sum of distinct integer powers
of phi with no two consecutive exponents. A007895(n) is the number of terms in the Zeckendorf
representation of n. Gerdemann conjectured that A007895(n) <= A055778(n) for all n, with equality
(for n >= 1) at 1, 7, 18, 19, 47, 48, 54, 123, ..., 2576, 2577, 2583, ... (the entry notes that
Shallit verified the inequality with an automaton).

We state: for every n and every base-phi representation of n (a finite set S of integer exponents
with no two consecutive, such that the sum of phi^k over k in S equals n), the Zeckendorf length of
n is at most the card of S; and for 1 <= n <= 2583, equality holds exactly for the listed values.
By Bergman, the representation exists and is unique, so the card of S is A055778(n).

Conventions: phi is `Real.goldenRatio`, powers are integer powers (zpow); A007895(n) is
`(Nat.zeckendorf n).length`.
-/

namespace OMA.S_oeis_a055778

/-- S is a base-phi representation of n: no two consecutive exponents, and the sum of the
corresponding integer powers of the golden ratio is n. -/
def IsPhiRep (n : ℕ) (S : Finset ℤ) : Prop :=
  (∀ k ∈ S, k + 1 ∉ S) ∧ ∑ k ∈ S, Real.goldenRatio ^ k = (n : ℝ)

/-- A007895(n): the number of terms in the Zeckendorf representation of n. -/
def zeckLen (n : ℕ) : ℕ := (Nat.zeckendorf n).length

/-- The values n with 1 <= n <= 2583 where equality is stated to hold. -/
def eqList : Finset ℕ :=
  {1, 7, 18, 19, 47, 48, 54, 123, 124, 130, 141, 142, 322, 323, 329, 340, 341, 369, 370, 376, 843,
    844, 850, 861, 862, 890, 891, 897, 966, 967, 973, 984, 985, 2207, 2208, 2214, 2225, 2226, 2254,
    2255, 2261, 2330, 2331, 2337, 2348, 2349, 2529, 2530, 2536, 2547, 2548, 2576, 2577, 2583}

theorem main : ∀ n : ℕ, ∀ S : Finset ℤ, IsPhiRep n S →
    zeckLen n ≤ S.card ∧ (1 ≤ n → n ≤ 2583 → (zeckLen n = S.card ↔ n ∈ eqList)) := by
  sorry

end OMA.S_oeis_a055778
