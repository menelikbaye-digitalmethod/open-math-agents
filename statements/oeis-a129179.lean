import Mathlib

/-!
# A129179: Kurkov's recurrence for Schroeder paths by area

Source: https://oeis.org/A129179 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

`T(n,k)` is the number of Schroeder paths of semilength `n` with area `k` between the path and the
x-axis. The entry's g.f. `G(t,z) = Sum T(n,k) t^k z^n` satisfies
`G(t,z) = 1 + z*G(t,z) + t*z*G(t,t^2*z)*G(t,z)` (first-return decomposition). Comparing
coefficients of `z^n`, the row polynomials `g(n) = Sum_k T(n,k) t^k` are `g(0) = 1` and
`g(n+1) = g(n) + t * Sum_{i=0..n} t^(2i) * g(i) * g(n-i)`; we use this as the definition.
Rows: `1; 1, 1; 1, 2, 1, 1, 1; 1, 3, 3, 3, 4, 3, 2, 1, 1, 1; ...`.

Conjecture (Mikhail Kurkov, Aug 03 2023): `T(n,k) = [z^k] R(n,0)`, where `R(0,q) = 1` and
`R(n,q) = Sum_{j=0..q + (q mod 2) + 1} z^j * R(n-1,j)` for `n > 0`, `q ≥ 0`.
-/

namespace OMA.S_oeis_a129179

open Polynomial

/-- Row polynomials of A129179 from the g.f. equation. -/
noncomputable def g : ℕ → ℕ[X]
  | 0 => 1
  | n + 1 => g n + X * ∑ i : Fin (n + 1), X ^ (2 * (i : ℕ)) * g i * g (n - i)

/-- The triangle `T(n,k)`. -/
noncomputable def T (n k : ℕ) : ℕ := (g n).coeff k

/-- Kurkov's polynomials `R(n,q)`. -/
noncomputable def R : ℕ → ℕ → ℕ[X]
  | 0, _ => 1
  | n + 1, q => ∑ j ∈ Finset.range (q + q % 2 + 2), X ^ j * R n j

/-- Kurkov's conjecture. -/
theorem main : ∀ n k : ℕ, T n k = (R n 0).coeff k := by
  sorry

end OMA.S_oeis_a129179
