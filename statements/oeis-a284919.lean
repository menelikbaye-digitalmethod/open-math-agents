import Mathlib

/-!
# OEIS A284919: even E with no prime p < E such that E - p and E + p are both prime

Source: https://oeis.org/A284919
Credit: Sudharsan Rajendiran

A284919 lists the even integers `E ≥ 0` such that there is no prime `p < E` with `E - p` and
`E + p` both prime (data 0, 2, 4, 6, 28, 38, 52, 58, ...). Bob Selcoe (Apr 2017) conjectures that,
except for `a(4) = 6`, all terms are coprime to 3.

Conventions: `InSeq E` is the defining property. The first term `a(1) = 0` is divisible by 3
(gcd(0, 3) = 3), so it is excluded explicitly; the conjecture is stated for positive terms other
than 6. (Checked numerically for E < 20000.)
-/

namespace OMA.S_oeis_a284919

/-- `E` is a term of A284919. -/
def InSeq (E : ℕ) : Prop :=
  Even E ∧ ¬ ∃ p : ℕ, p.Prime ∧ p < E ∧ (E - p).Prime ∧ (E + p).Prime

theorem main : ∀ E : ℕ, InSeq E → 0 < E → E ≠ 6 → Nat.Coprime E 3 := by
  sorry

end OMA.S_oeis_a284919
