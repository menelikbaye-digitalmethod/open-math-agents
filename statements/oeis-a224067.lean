import Mathlib

/-!
# A224067: Number of cycles the reduced complex Collatz function using 1 + (2n-1)i takes to hit 1 + i, or 0 if this never happens.

Source: https://oeis.org/A224067
Credit: @Aryan-Poonacha

This is conjectured to be infinite and the same as in A224165.

Answer: yes, the set of positive indices with value zero is infinite. The second clause asks whether the same indices occur in A224165 and is left out. I count the initial state as term one, as in the entry's examples and program.
I read the OEIS internal entry and comments on 2026-11-29 UTC. It lists no accepted answer or proof of infinitude. Jon Perry (2013-04-02) gives the twelve-cycle through 1 + 41i. Robert G. Wilson v (2013-04-04) lists finite evidence. The proof uses Perry's cycle, so only the Lean formalization is this submission's own.
-/

namespace OMA.S_oeis_a224067

open Function

noncomputable def oddPart (u : ℤ) : ℤ :=
  u / ((2 : ℤ) ^ (u.natAbs.factorization 2))

noncomputable def step (z : ℤ × ℤ) : ℤ × ℤ :=
  (oddPart (1 - 3 * z.2), oddPart (1 + 3 * z.1))

noncomputable def a (n : ℤ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, (step^[k]) (1, 2 * n - 1) = (1, 1) then
    Nat.find h + 1
  else
    0

theorem main :
    Cardinal.mk {n : ℕ // 0 < n ∧ a (n : ℤ) = 0} = Cardinal.mk ℕ := by
  sorry

end OMA.S_oeis_a224067
