import Mathlib

/-!
# OEIS A262981: k divides the least positive integer with exactly k divisors

Source: https://oeis.org/A262981
Credit: Sudharsan Rajendiran

A262981 lists the numbers k such that A005179(k), the least positive integer having exactly k
divisors, is divisible by k. Vladimir Letsko (Dec 2016) states two conjectures:
1. If b is in the sequence, then A005179(b) is in the sequence too.
2. For every positive integer b, with b_1 = A005179(b), b_2 = A005179(b_1), and so on, some b_k
   (k >= 1) is in the sequence.
We state both, as a conjunction.

Conventions: A005179(n) = sInf of the positive m with exactly n divisors (such m exist for n >= 1);
membership in A262981 is 1 <= k and k divides A005179(k); b_k is the k-fold iterate of A005179.
-/

namespace OMA.S_oeis_a262981

/-- A005179(n): the least positive integer with exactly n divisors. -/
noncomputable def A005179 (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m.divisors.card = n}

/-- Membership in A262981. -/
def InSeq (k : ℕ) : Prop :=
  1 ≤ k ∧ k ∣ A005179 k

theorem main :
    (∀ b : ℕ, InSeq b → InSeq (A005179 b)) ∧
      ∀ b : ℕ, 1 ≤ b → ∃ k : ℕ, 1 ≤ k ∧ InSeq (A005179^[k] b) := by
  sorry

end OMA.S_oeis_a262981
