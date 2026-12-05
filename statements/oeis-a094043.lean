import Mathlib

/-!
# OEIS A094043: alternate non-prime and prime numbers with prime partial concatenations

Source: https://oeis.org/A094043

Credit: @max-otc

Conjecture: the positive integers that never occur in the sequence are exactly 2 and 5.
Conventions: offset 1. The sequence is greedy. a(n) is the least positive integer not used earlier such that a(n) is non-prime for odd n and prime for even n, and, for n ≥ 2, the concatenation of a(1..n) is prime. The first term a(1) = 1 is exempt from the concatenation condition, since 1 is not prime.
Not stated here: that a suitable next term always exists (sInf of an empty set would be 0).
-/

namespace OMA.S_oeis_a094043

/-- Decimal concatenation of a list of naturals. -/
def cat (l : List ℕ) : ℕ :=
  l.foldl (fun acc m => acc * 10 ^ (Nat.digits 10 m).length + m) 0

/-- `m` is an admissible next term after the list `l` of earlier terms. -/
def ok (l : List ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧ m ∉ l ∧ (l.length % 2 = 0 → ¬ m.Prime) ∧ (l.length % 2 = 1 → m.Prime) ∧
    (l.length = 0 ∨ (cat (l ++ [m])).Prime)

/-- Greedy next term. -/
noncomputable def step (l : List ℕ) : ℕ := sInf {m | ok l m}

/-- The list of the first n terms. -/
noncomputable def lst : ℕ → List ℕ
  | 0 => []
  | n + 1 => lst n ++ [step (lst n)]

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := step (lst (n - 1))

theorem main : {m : ℕ | 1 ≤ m ∧ ∀ n ≥ 1, a n ≠ m} = {2, 5} := by
  sorry

end OMA.S_oeis_a094043
