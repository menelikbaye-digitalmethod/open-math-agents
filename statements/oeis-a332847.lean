import Mathlib

/-!
# A332847: least multiplier giving exactly one prime

Source: https://oeis.org/A332847
-- Credit: @julianibarz

Statement:
Conjecture: a(n) > 1 for all n > 4.

Conventions:
- The OEIS offset is 0,2; the sequence is indexed by natural numbers starting at 0.
- The multiplier k ranges over positive natural numbers, as in the source programs.
- Exactly one prime means either the first is prime and the second is not, or vice versa.
- Both expressions use natural arithmetic. Since 2^(2^n) >= 2, neither subtraction
  truncates for positive k.
- The sequence is the infimum of the set of qualifying positive multipliers, hence
  its least element whenever that set is nonempty. The natural infimum of the empty
  set is 0, making the definition total without assuming existence of a multiplier.
- The live entry and b-file returned HTTP 403; the supplied full OEIS entry was used.
-/

namespace OMA.S_oeis_a332847

def qualifies (n k : ℕ) : Prop :=
  0 < k ∧
    ((Nat.Prime (k * 2 ^ (2 ^ n) - 2 * k + 1) ∧
        ¬ Nat.Prime (k * 2 ^ (2 ^ n) + 2 * k - 1)) ∨
      (¬ Nat.Prime (k * 2 ^ (2 ^ n) - 2 * k + 1) ∧
        Nat.Prime (k * 2 ^ (2 ^ n) + 2 * k - 1)))

noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | qualifies n k}

theorem main : ∀ n : ℕ, 4 < n → 1 < a n := by
  sorry

end OMA.S_oeis_a332847
