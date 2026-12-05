import Mathlib

/-!
# A385658: Least prime p < 2n*(n+1) such that the polynomial Sum_{k=1..n} tau(k)*x^(n-k)
is irreducible modulo p, or 1 if such p does not exist, where tau is Ramanujan's tau
function given by A000594.

Source: https://oeis.org/A385658
Credit: @Mingjaam

The source conjectures: a(n) > 1 for all n > 1. In other words, for each n = 2,3,...
the polynomial x^(n-1) + tau(2)*x^(n-2) + ... + tau(n) is irreducible modulo some
prime p < 2n*(n+1).

Reading used here: tau is Ramanujan's tau function (A000594), defined by the eta
product q * Product_{j >= 1} (1 - q^j)^24 (the generating function given in A000594).
Since the coefficient of q^n in that product is unaffected by the factors with j > n,
it is read as the coefficient of X^n in the finite product
X * Product_{j = 1..n} (1 - X^j)^24 over Z[X]. The first values
tau(1..10) = 1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920 agree
with A000594, and the source's example a(5) = 59 (the least prime p < 60 for which
x^4 - 24*x^3 + 252*x^2 - 1472*x + 4830 is irreducible modulo p) holds under this
reading.
-/

open Polynomial

namespace OMA.S_oeis_a385658

/-- Ramanujan's tau function (A000594): tau(n) = [q^n] q * Product_{j >= 1} (1 - q^j)^24. -/
noncomputable def ramanujanTau (n : ℕ) : ℤ :=
  (X * Finset.prod (Finset.Icc 1 n) (fun j => ((1 : ℤ[X]) - X ^ j) ^ 24)).coeff n

/-- P_n(x) = Sum_{k=1..n} tau(k) x^(n-k). -/
noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Icc 1 n, C (ramanujanTau k) * X ^ (n - k)

theorem main : ∀ n : ℕ, 1 < n →
    ∃ p : ℕ, Nat.Prime p ∧ p < 2 * n * (n + 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p))) := by
  sorry

end OMA.S_oeis_a385658
