import Mathlib

/-!
# OEIS A374284: greedy sequence with radical-divisibility condition

Source: https://oeis.org/A374284
Credit: @max-otc

Claim: the sequence a (a(1)=1, a(2)=2, then a(n) is the least k not yet used such that
omega(k) > omega(a(n-1)), or rad(k) divides a(n-1)) is a permutation of the positive integers.
Conventions: offset 1; the rule is taken from the OEIS comment on the greedy algorithm.
Permutation is stated as `Set.BijOn` from {n ≥ 1} to {m ≥ 1}.
-/

namespace OMA.S_oeis_a374284

/-- Whether k is an allowed next term after the list l (last element is the previous term). -/
def allowed (l : List ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ l ∧
    ((l.getLastD 1).primeFactors.card < k.primeFactors.card ∨
      k.primeFactors.prod id ∣ l.getLastD 1)

/-- The least allowed next term. -/
noncomputable def next (l : List ℕ) : ℕ := sInf {k | allowed l k}

/-- The list of the first n+2 terms. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => build n ++ [next (build n)]

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (build (n - 2)).getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a374284
