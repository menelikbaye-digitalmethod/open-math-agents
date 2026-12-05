import Mathlib

/-!
# A126347: Kurkov's array gives the reversed row polynomials

Source: https://oeis.org/A126347 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

Row `n` of A126347 lists the coefficients of `B(n,q)`, where `B(0,q) = 1` and
`B(n,q) = Sum_{k=0..n-1} C(n-1,k) * B(k,q) * q^k` for `n > 0`. Rows begin `1; 1; 1, 1; 1, 2, 1, 1;
1, 3, 3, 4, 2, 1, 1; ...`, so row `n` has `n(n-1)/2 + 1` terms (degree `C(n,2)`).

Conjecture (Mikhail Kurkov, Jul 06 2025): `R(n,n)` is the `(n+1)`-th reversed row polynomial, where
`R(0,0) = 1` and `R(n,k) = R(n-1,n-1) + x^n * Sum_{j=0..k-1} R(n-1,j)` for `0 ≤ k ≤ n`.

Conventions:
* Rows are indexed from `0` (the entry's offset), so the `(n+1)`-th row is `B(n+1,q)`, and
  reversing its `C(n+1,2) + 1` coefficients is `Polynomial.reflect (C(n+1,2))`.
  The entry's check values: `R(1,1) = 1 + x`, `R(2,2) = 1 + x + 2x^2 + x^3`.
* `R 0 k` for `k > 0` lies outside the array; we set it to `1` and never use it.
-/

namespace OMA.S_oeis_a126347

open Polynomial

/-- The row polynomials `B(n,q)` of A126347. -/
noncomputable def B : ℕ → ℕ[X]
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), (n.choose k : ℕ[X]) * B k * X ^ (k : ℕ)

/-- Kurkov's array `R(n,k)` (used for `k ≤ n`). -/
noncomputable def R : ℕ → ℕ → ℕ[X]
  | 0, _ => 1
  | n + 1, k => R n n + X ^ (n + 1) * ∑ j ∈ Finset.range k, R n j

/-- Kurkov's conjecture: `R(n,n)` is row `n+1` of A126347 read in reverse. -/
theorem main : ∀ n : ℕ, R n n = (B (n + 1)).reflect ((n + 1).choose 2) := by
  sorry

end OMA.S_oeis_a126347
