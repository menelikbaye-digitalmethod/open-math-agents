import Mathlib

/-!
# Möbius inversion: μ * ζ = 1

The question bounds `∑_{n | N_k} μ(n)·ψ(αn)` over the divisors of a primorial. Formalized here: the
divisor-sum identity of the Möbius function behind such sums: `μ * ζ = 1` in the ring of arithmetic
functions, that is `∑_{d | n} μ(d)` is `1` for `n = 1` and `0` otherwise.

Source: https://mathoverflow.net/questions/498188
-/

namespace OMA.S_mo_498188

theorem main : (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 := by
  sorry

end OMA.S_mo_498188
