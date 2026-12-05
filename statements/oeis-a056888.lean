import Mathlib

/-!
# A056888: number of k such that the digit sum of 9^k is 9n

Source: https://oeis.org/A056888
Credit: @max-otc

Claim: for every n ≥ 1 the set of k with digitsum(9^k) = 9n is finite (a theorem, Senge-Straus and Stewart), and the listed OEIS data terms a(1..99) hold (conjectural except a(1)).
Conventions: offset 1, k ranges over all natural numbers, a(n) is the cardinality of the set of such k.
Not stated here: values of a(n) beyond the listed data.
-/

namespace OMA.S_oeis_a056888

/-- The set of k with digit sum of 9^k equal to 9n. -/
def S (n : ℕ) : Set ℕ := {k | (Nat.digits 10 (9 ^ k)).sum = 9 * n}

/-- a(n) = number of k such that the digit sum of 9^k is 9n. -/
noncomputable def a (n : ℕ) : ℕ := (S n).ncard

/-- The OEIS data, starting at n = 1. -/
def data : List ℕ :=
  [2,3,2,0,4,1,3,1,1,5,2,2,3,1,0,3,6,2,3,0,0,4,1,3,1,4,1,1,0,1,3,2,3,5,1,1,3,3,2,5,0,3,3,1,1,3,2,2,0,2,1,5,2,1,1,1,1,3,4,5,1,0,1,3,2,1,2,4,5,1,1,2,1,0,1,2,4,1,2,5,0,2,4,3,2,2,1,2,2,2,0,2,3,2,1,5,1,0,4]

theorem main : (∀ n : ℕ, 1 ≤ n → (S n).Finite) ∧
    (∀ i : ℕ, i < data.length → a (i + 1) = data.getD i 0) := by
  sorry

end OMA.S_oeis_a056888
