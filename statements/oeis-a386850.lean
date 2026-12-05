import Mathlib

/-!
# A386850: Least prime n < p <= (n-1)*(2n-1) such that Sum_{k=1..n} x^(n-k)/k! is
irreducible modulo p, or 1 if such a prime p does not exist.

Source: https://oeis.org/A386850
Credit: @Mingjaam

The source conjectures that a(n) > 1 for all n > 1, i.e. that for any integer n > 1
there is a prime p with n < p <= (n-1)*(2n-1) such that the polynomial
f_n(x) = Sum_{k=1..n} x^(n-k)/k! is irreducible modulo p.

Reading used here: since n < p, n! is invertible modulo p, so clearing denominators
by multiplying f_n by n! gives the integer polynomial
P_n(x) = Sum_{k=1..n} (n!/k!) x^(n-k), and "irreducible modulo p" is read as
Irreducible of P_n reduced modulo p, in (ZMod p)[X].
-/

open Polynomial

namespace OMA.S_oeis_a386850

/-- `P_n(x) = Sum_{k=1..n} (n! / k!) x^(n-k)`: the source polynomial
`Sum_{k=1..n} x^(n-k)/k!` cleared of denominators (multiplied by n!). -/
noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Icc 1 n, C (Int.ofNat (Nat.factorial n / Nat.factorial k)) * X ^ (n - k)

theorem main : ∀ n : ℕ, 1 < n →
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ (n - 1) * (2 * n - 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p))) := by
  sorry

end OMA.S_oeis_a386850
