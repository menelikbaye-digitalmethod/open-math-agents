import Mathlib

/-!
# A ratio of partial Bell polynomials at the squares of odd double factorials

The question considers the partial (exponential) Bell polynomials `B_{n,k}(x_1, x_2, ...)` evaluated
at `x_1, x_2, x_3, ... = 1, 0, 1, 0, 9, 0, 225, 0, ...`, i.e. `x_{2j+1} = ((2j-1)!!)²` and
`x_{2j} = 0` (with `(-1)!! = 1`). It recalls that
`B_{ℓ+2m+2,ℓ}(...) / B_{ℓ+2m,ℓ}(...) = (ℓ + 2m)²`
holds for `ℓ = 1, 2` (and every `m`), but fails for `ℓ ≥ 3`, and asks for the general ratio.

This file formalizes the recalled identity for `ℓ = 1` and `ℓ = 2` and every `m` with `0 ≤ m ≤ 12`
(a finite range; the identity for all `m`, the failure for `ℓ ≥ 3` and the requested general
formula are not formalized). The partial Bell polynomials are defined by the standard recurrence
`B_{0,0} = 1`, `B_{n,0} = 0 = B_{0,k}` for `n, k ≥ 1`,
`B_{n,k} = ∑_{i=1}^{n} C(n-1, i-1) x_i B_{n-i,k-1}` (Comtet), here specialized to the values `x_i`
above. The recurrence is implemented with a fuel parameter (`n + 1` is enough).

Source: https://mathoverflow.net/questions/456701
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_456701

/-- `x_i` for `i ≥ 1`: `x_{2j+1} = ((2j-1)!!)²` and `x_{2j} = 0` (the truncated subtraction
`1 - 2 = 0` gives `0!! = 1 = (-1)!!` for `i = 1`). -/
def x (i : ℕ) : ℕ := if i % 2 = 1 then ((i - 2).doubleFactorial) ^ 2 else 0

/-- Fuel-bounded recurrence for the partial Bell polynomial `B_{n,k}` evaluated at the `x_i`. -/
def bellAux (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun n k => if n = 0 ∧ k = 0 then 1 else 0)
    (fun _ ih n k =>
      if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0
      else ∑ i ∈ Finset.range n, (n - 1).choose i * x (i + 1) * ih (n - 1 - i) (k - 1)) fuel

/-- The partial Bell polynomial `B_{n,k}(x_1, x_2, ...)` evaluated at the values `x_i` above. -/
def B (n k : ℕ) : ℕ := bellAux (n + 1) n k

/-- Controls: `B_{4,2}(x) = 4 x_1 x_3 + 3 x_2² = 4` and `B_{5,2}(x) = 5 x_1 x_4 + 10 x_2 x_3 = 0`. -/
example : B 4 2 = 4 ∧ B 5 2 = 0 := by decide +kernel

theorem main : ∀ ℓ ∈ Finset.Icc 1 2, ∀ m ∈ Finset.range 13,
    (B (ℓ + 2 * m + 2) ℓ : ℚ) / (B (ℓ + 2 * m) ℓ : ℚ) = ((ℓ : ℚ) + 2 * m) ^ 2 := by
  sorry

end OMA.S_mo_456701
