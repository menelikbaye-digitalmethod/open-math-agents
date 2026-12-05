import Mathlib

/-!
# A088614: alternating prime and composite terms with every partial concatenation prime

Source: https://oeis.org/A088614
Credit: @max-otc

Claim (conjecture on the OEIS page): 1 and 5 are the only two odd numbers that are not terms of the sequence.
Conventions: offset 1. a(n) is the smallest number not used earlier such that the concatenation of a(1..n) is prime. Odd-indexed terms must be prime, and even-indexed terms must be composite (greater than 1 and not prime).
The sequence is built greedily as lists, and the next term is taken with sInf.
-/

namespace OMA.S_oeis_a088614

/-- Decimal concatenation of a list of naturals, left to right. -/
def conc (l : List ℕ) : ℕ :=
  l.foldl (fun acc k => acc * 10 ^ (Nat.digits 10 k).length + k) 0

/-- Next term given the terms so far. An even length means the next index is odd, so the term must be prime. Otherwise it must be composite. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k | k ∉ l ∧ (if l.length % 2 = 0 then k.Prime else (1 < k ∧ ¬ k.Prime)) ∧
    (conc (l ++ [k])).Prime}

/-- The first n terms. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => []
  | n + 1 => seqList n ++ [next (seqList n)]

/-- a(n) for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (seqList n).getD (n - 1) 0

/-- Every odd number other than 1 and 5 is a term, and 1 and 5 are not. -/
theorem main : ∀ k : ℕ, Odd k → ((¬ ∃ n, 1 ≤ n ∧ a n = k) ↔ (k = 1 ∨ k = 5)) := by
  sorry

end OMA.S_oeis_a088614
