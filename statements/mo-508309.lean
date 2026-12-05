import Mathlib

/-!
# MathOverflow 508309: The digits of 1/P(n) in base n+m

Source: https://mathoverflow.net/questions/508309
Credit: @YevhenDiachenko0

The post states a conjecture and asks how to show it: let `P ∈ ℤ[x]` be monic, `m ∈ ℕ`, let `d_k(n)` be
the `k`-th digit after the point of `1/P(n)` in base `n + m`, and let `a_k` be the coefficient of `x^k`
in the expansion of `1/P((1 - m x)/x)`. Assume `a_k > 0` for all sufficiently large `k`, and let `i_k`
be the least integer such that `d_k(n) = a_k` whenever `n ≥ a_(k+1) + i_k`. Conjecture: the sequence
`(i_k)` converges to a finite limit. `main` is this conjecture.

Conventions. `1/P((1 - m x)/x)` is the power series `x^d / ∑ α_i x^(d-i) (1 - m x)^i` over `ℚ`
(`d = deg P`, `P = ∑ α_i x^i`), as in the post. The digit is `⌊(n+m)^k / P(n)⌋ mod (n+m)`
(the usual digit when `0 < 1/P(n) < 1`; when `P(n) ≤ 0` the value is a junk value). `n` ranges over
`ℕ`. The hypothesis on `i` says that for all sufficiently large `k`, `i k` is the least element of
the set of integers `j` with `∀ n, a_(k+1) + j ≤ n → d_k(n) = a_k`. Convergence is convergence of
`(i_k)` as a real sequence.
-/

namespace OMA.S_mo_508309

open Polynomial

/-- The denominator `∑ α_i x^(d-i) (1 - m x)^i` in
`1 / P((1 - m x)/x) = x^d / ∑ α_i x^(d-i) (1 - m x)^i`, where `P = ∑ α_i x^i` has degree `d`. -/
noncomputable def denomPoly (P : ℤ[X]) (m : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    C (P.coeff i : ℚ) * X ^ (P.natDegree - i) * (1 - C (m : ℚ) * X) ^ i

/-- `a_k = C_k(1 / P((1 - m x)/x))`: the coefficient of `x^k` in the power series expansion. -/
noncomputable def a (P : ℤ[X]) (m k : ℕ) : ℚ :=
  PowerSeries.coeff k
    (PowerSeries.X ^ P.natDegree * ((denomPoly P m : ℚ[X]) : PowerSeries ℚ)⁻¹)

/-- `d_k(n)`: the `k`-th digit after the point of `1 / P(n)` in base `n + m`. -/
noncomputable def digit (P : ℤ[X]) (m k n : ℕ) : ℤ :=
  ⌊((n + m : ℕ) : ℚ) ^ k / ((P.eval (n : ℤ) : ℤ) : ℚ)⌋ % ((n + m : ℕ) : ℤ)

theorem main : ∀ (P : ℤ[X]) (m : ℕ), P.Monic →
    (∀ᶠ k in Filter.atTop, 0 < a P m k) →
    ∀ i : ℕ → ℤ,
      (∀ᶠ k in Filter.atTop,
        IsLeast {j : ℤ | ∀ n : ℕ, a P m (k + 1) + (j : ℚ) ≤ (n : ℚ) →
          (digit P m k n : ℚ) = a P m k} (i k)) →
      ∃ L : ℝ, Filter.Tendsto (fun k => (i k : ℝ)) Filter.atTop (nhds L) := by
  sorry

end OMA.S_mo_508309
