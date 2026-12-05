import Mathlib

/-!
# A136774: n! never ends in this many 0's in base 16

Source: https://oeis.org/A136774
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The sequence (offset 1) lists, in increasing order, the numbers `m` such that no factorial
ends in exactly `m` zeros when written in base 16: 62, 94, 110, 118, 126, 158, 174, ...

Conjecture (Charles R Greathouse IV, Sep 22 2016): `a(n) ~ 16n`.

Formalization notes:
* `k!` ends in exactly `m` zeros in base 16 iff `16^m` divides `k!` and `16^(m+1)` does not.
* `a n` is `Nat.nth` of the defining predicate at index `n - 1`, matching the offset 1
  (`a 1 = 62`).
* `~` is asymptotic equivalence as `n → ∞` (`Asymptotics.IsEquivalent` along `Filter.atTop`).
-/

namespace OMA.S_oeis_a136774

/-- No factorial ends in exactly `m` zeros in base 16. -/
def Missed (m : ℕ) : Prop :=
  ¬ ∃ k : ℕ, 16 ^ m ∣ Nat.factorial k ∧ ¬ 16 ^ (m + 1) ∣ Nat.factorial k

/-- A136774(n): the `n`-th number of zeros (from `n = 1`) that no factorial has in base 16. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth Missed (n - 1)

/-- `a(n) ~ 16 n`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 16 * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a136774
