import Mathlib

/-!
# OEIS A302495: every k > 1 appears

Source: https://oeis.org/A302495
Credit: @max-otc

a(n) is the least k such that k * A005277(n) is a totient value (a term of A002202).
Conjecture: every k > 1 eventually appears in the sequence.
Convention: A005277 is the set of positive even N that are not values of phi. Since a runs over all of them, the claim is stated over all nontotients N, without indexing by n.
-/

namespace OMA.S_oeis_a302495

/-- A positive even number that is not a value of Euler's totient (A005277 membership). -/
def IsNontotient (N : ℕ) : Prop :=
  0 < N ∧ Even N ∧ ¬ ∃ m : ℕ, Nat.totient m = N

/-- t is a value of the totient function (A002202 membership). -/
def IsTotientValue (t : ℕ) : Prop := ∃ m : ℕ, Nat.totient m = t

/-- Every k > 1 is the least j ≥ 1 with j * N a totient value, for some nontotient N. -/
theorem main : ∀ k : ℕ, 1 < k → ∃ N : ℕ, IsNontotient N ∧
    IsLeast {j : ℕ | 0 < j ∧ IsTotientValue (j * N)} k := by
  sorry

end OMA.S_oeis_a302495
