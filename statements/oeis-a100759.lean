import Mathlib

/-!
# OEIS A100759: every prime occurs

Source: https://oeis.org/A100759
Credit: @max-otc

Sequence: a(1) = 2, and a(n) is the least prime not occurring earlier such that the decimal
concatenation of a(1..n) has least prime factor prime(n). Offset 1.
Conjecture: every prime is a term of the sequence.
Conventions: `cat` concatenates decimal expansions; `nth Nat.Prime k` is prime(k+1).
-/

namespace OMA.S_oeis_a100759

/-- Decimal concatenation of a list of numbers, in order. -/
def cat (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0

/-- Next term given the earlier terms: least prime not already used such that the
concatenation has least prime factor prime(length+1). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p ∉ l ∧ Nat.minFac (cat (l ++ [p])) = Nat.nth Nat.Prime l.length}

/-- The list of the first k terms. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => []
  | k + 1 => seqList k ++ [next (seqList k)]

/-- A100759 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (seqList n).getD (n - 1) 0

/-- Every prime is a member of the sequence. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p := by
  sorry

end OMA.S_oeis_a100759
