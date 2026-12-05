import Mathlib

/-!
# A341860: least k with psi(k^2)/k = n always exists

Source: https://oeis.org/A341860
-- Credit: @julianibarz

Statement:
A341860: a(n) is the least k such that A341857(k) = psi(k^2)/k = n, or 0 if no such k exists.
Conjecture: a(n) > 0 for all n.

Conventions:
- psi is the Carmichael lambda function (A002322), as in the OEIS Mathematica program
  (CarmichaelLambda): psi(N) is the least m > 0 such that a^m = 1 (mod N) for every a
  coprime to N. Here `psi N` is the infimum of such m; for N > 0 the set is nonempty
  (m = totient N works), so this is exactly the Carmichael function.
- A341857(k) = psi(k^2)/k for k >= 1 (an exact division, see A341857); written with
  natural-number division.
- a(n) is the least k >= 1 with A341857(k) = n, and 0 if there is none (sInf of the empty
  set of naturals is 0). The offset of A341860 is 1, so the conjecture is for all n >= 1.
-/

namespace OMA.S_oeis_a341860

/-- `m` is a positive exponent with `a ^ m ≡ 1 (mod n)` for all `a` coprime to `n`. -/
def IsUniversalExponent (n m : ℕ) : Prop :=
  0 < m ∧ ∀ a : ℕ, Nat.Coprime a n → a ^ m ≡ 1 [MOD n]

/-- Carmichael lambda function psi(n) (A002322). -/
noncomputable def psi (n : ℕ) : ℕ := sInf {m : ℕ | IsUniversalExponent n m}

/-- A341857(k) = psi(k^2)/k. -/
noncomputable def A341857 (k : ℕ) : ℕ := psi (k ^ 2) / k

/-- A341860(n): least k >= 1 with A341857(k) = n, or 0 if no such k exists. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ A341857 k = n}

/-- Conjecture: a(n) > 0 for all n >= 1. -/
theorem main : ∀ n : ℕ, 0 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a341860
