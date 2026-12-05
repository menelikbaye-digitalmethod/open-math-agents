import Mathlib

/-!
# OEIS A334052: variant of Van Eck's sequence with partial sums

Source: https://oeis.org/A334052
Credit: @max-otc

Claim: the sequence is well defined. For every n ≥ 4, a(n-1) equals some partial sum
a(n-1-i) + ... + a(n-1-i+k) with 0 ≤ k < i, for some positive offset i.
Conventions: offset 1, with a(1)=1, a(2)=0, a(3)=1. The start index n-1-i must be at least 1,
so 1 ≤ i ≤ n-2. In the computable definition, a missing offset gives the fallback 0,
which the conjecture says never happens.
-/

namespace OMA.S_oeis_a334052

/-- Offset `i` is valid for the list `L` (first term first): some partial sum of `k+1` terms,
starting `i` places before the last term, equals the last term. -/
def ok (L : List ℕ) (i : ℕ) : Prop :=
  ∃ k < i, ((L.drop (L.length - 1 - i)).take (k + 1)).sum = L.getLastD 0

instance (L : List ℕ) (i : ℕ) : Decidable (ok L i) := by
  unfold ok
  infer_instance

/-- The next term: the least valid positive offset `i < length`, or 0 if none exists. -/
def next (L : List ℕ) : ℕ :=
  ((List.range L.length).find? (fun i => decide (0 < i) && decide (ok L i))).getD 0

/-- The list of the first `n+3` terms. -/
def build : ℕ → List ℕ
  | 0 => [1, 0, 1]
  | n + 1 => build n ++ [next (build n)]

/-- The sequence, with offset 1. -/
def a (n : ℕ) : ℕ := (build n).getD (n - 1) 0

theorem main : ∀ n : ℕ, 4 ≤ n → ∃ i : ℕ, 0 < i ∧ i ≤ n - 2 ∧ ∃ k < i,
    ∑ j ∈ Finset.range (k + 1), a (n - 1 - i + j) = a (n - 1) := by
  sorry

end OMA.S_oeis_a334052
