import Mathlib

/-!
# A361515: conjecture that the sequence is a permutation of the positive integers

Source: https://oeis.org/A361515
Credit: @max-otc

Claim: A361515(n) is the index of the first appearance of n in A361511, or -1 if n never appears. The conjecture is that A361515 is a permutation of the positive integers.
Conventions: offset 1. A361511 has a(1) = 1. If a(n-1) is novel (not among a(1..n-2)), then a(n) = d(a(n-1)). Otherwise, if a(n-1) is the t-th non-novel term, a(n) = a(n-1) + d(a(t)), with a(t) the term at index t.
'Permutation' is stated as: every value is a positive integer (so none is -1), every positive integer occurs, and there are no repeats.
-/

namespace OMA.S_oeis_a361515

/-- One step: extend the list of terms by the next term of A361511. -/
def step (l : List ℕ) : List ℕ :=
  let m := l.length
  let x := l.getD (m - 1) 0
  if x ∈ l.dropLast then
    let t := ((List.range m).filter (fun i => l.getD i 0 ∈ l.take i)).length
    l ++ [x + (Nat.divisors (l.getD (t - 1) 0)).card]
  else
    l ++ [(Nat.divisors x).card]

/-- The list of the first n+1 terms of A361511. -/
def lst : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => step (lst n)

/-- A361511 with offset 1. -/
def a (n : ℕ) : ℕ := (lst (n - 1)).getD (n - 1) 0

open Classical in
/-- A361515 with offset 1: the first index where n appears in A361511, or -1. -/
noncomputable def b (n : ℕ) : ℤ :=
  if ∃ k, 1 ≤ k ∧ a k = n then ((sInf {k : ℕ | 1 ≤ k ∧ a k = n} : ℕ) : ℤ) else -1

theorem main :
    (∀ n, 1 ≤ n → 1 ≤ b n) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n, 1 ≤ n ∧ b n = (m : ℤ)) ∧
    (∀ n₁ n₂, 1 ≤ n₁ → 1 ≤ n₂ → b n₁ = b n₂ → n₁ = n₂) := by
  sorry

end OMA.S_oeis_a361515
