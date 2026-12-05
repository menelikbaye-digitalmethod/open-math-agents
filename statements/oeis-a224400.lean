import Mathlib

/-!
# OEIS A224400: composite numbers that become prime when their digits are sorted into nondecreasing order

Source: https://oeis.org/A224400
Credit: @max-otc

Claim (conjecture on the OEIS page): a(n) ~ 7.75*n as n tends to infinity.
Conventions: offset 1, so a(1) = 20 is the least composite k whose digits, sorted into nondecreasing order, form a prime. Leading zeros that arise from sorting are dropped, so 20 gives 02 = 2.
Sorting is done on the little-endian digit list in nonincreasing order, which is nondecreasing order when read from the most significant digit.
-/

namespace OMA.S_oeis_a224400

/-- The number obtained by putting the decimal digits of `k` in nondecreasing order, most significant digit first. -/
def sortDigits (k : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 k).insertionSort (fun a b => b ≤ a))

/-- `k` is composite and its digit-sorted version is prime. -/
def P (k : ℕ) : Prop :=
  1 < k ∧ ¬ Nat.Prime k ∧ Nat.Prime (sortDigits k)

/-- A224400 with offset 1: `a n` is the n-th such number, so `a 1 = 20`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (7.75 : ℝ) * n) := by
  sorry

end OMA.S_oeis_a224400
