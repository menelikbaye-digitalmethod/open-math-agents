import Mathlib

/-!
# OEIS A216231: Fibonacci with priority for primes

Source: https://oeis.org/A216231
Credit: @max-otc

Claim: there exist arbitrarily long chains of consecutive prime terms, i.e. for every L there is n with a(n), ..., a(n+L-1) all prime.
Conventions: offset 0, a(0)=0, a(1)=1. For n ≥ 2, a(n) = a(n-1) + a(k) with k maximal in 1..n-2 such that the sum is prime; if there is no such k, a(n) = a(n-1) + a(n-2).
The sequence is built as a list of its first terms.
-/

namespace OMA.S_oeis_a216231

/-- Next term given the list of all previous terms (indices 0..m-1). -/
def step (l : List ℕ) : ℕ :=
  let m := l.length
  let last := l.getD (m - 1) 0
  match ((List.range (m - 1)).filter (fun k => 0 < k ∧ (last + l.getD k 0).Prime)).getLast? with
  | some k => last + l.getD k 0
  | none => last + l.getD (m - 2) 0

/-- The list of the first n+2 terms a(0..n+1). -/
def seqList : ℕ → List ℕ
  | 0 => [0, 1]
  | n + 1 => seqList n ++ [step (seqList n)]

/-- The sequence A216231. -/
def a (n : ℕ) : ℕ := (seqList n).getD n 0

theorem main : ∀ L : ℕ, ∃ n : ℕ, ∀ i < L, (a (n + i)).Prime := by
  sorry

end OMA.S_oeis_a216231
