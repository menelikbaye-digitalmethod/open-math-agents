import Mathlib

namespace OMA.S_oeis_a093456

/-!
# OEIS A093456

Product of composite numbers among next n numbers, i.e., the product of all composite numbers
between n*(n-1)/2 + 1 and n*(n+1)/2 (inclusive), with empty product equal to 1.

OEIS Comment:
  Conjecture: There are finitely many numbers such that a(n) is not == 0 (mod a(n-1)).
-/

/-- A natural number `m` is composite if `m >= 2` and `m` is not prime. -/
def IsComposite (m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ Nat.Prime m

instance (m : ℕ) : Decidable (IsComposite m) := by
  unfold IsComposite; infer_instance

/-- OEIS A093456 (`n >= 1`): product of all composite numbers in `[n*(n-1)/2 + 1, n*(n+1)/2]`. -/
def a093456 (n : ℕ) : ℕ :=
  ∏ m ∈ (Finset.Icc (n * (n - 1) / 2 + 1) (n * (n + 1) / 2)).filter IsComposite, m

/-- Conjecture (OEIS A093456): there are only finitely many `n >= 2` such that
`a(n-1)` does not divide `a(n)`. -/
theorem main :
    {n : ℕ | 2 ≤ n ∧ ¬ (a093456 (n - 1) ∣ a093456 n)}.Finite := by
  sorry

end OMA.S_oeis_a093456
