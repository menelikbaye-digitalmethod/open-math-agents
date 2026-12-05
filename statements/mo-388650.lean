import Mathlib

/-!
# Asymptotics of a combinatorial series

Source: https://mathoverflow.net/questions/388650
Credit: @lucataco

The question asks for the exact asymptotics of the series
`F(q) = ∑_{k ≥ 1} q^(k^2) / (q;q)_k^2` as `q → 1⁻`, where
`(q;q)_k = (1 - q)(1 - q^2) ⋯ (1 - q^k)` is the q-Pochhammer symbol. In the asker's words:
can we get the exact leading order `f(1 - q)` for some explicit function `f`, that is,
`F(q) / f(1 - q) → 1` as `q → 1⁻`?

Status on the page: no answer.

`main` states that the explicit function
`f(ε) = sqrt(ε / (2π)) * exp(π^2 / (6ε) - π^2 / 12)`
has this property: `F(q) / f(1 - q) → 1` as `q` tends to `1` from the left.
Encoding: `qPoch q k = ∏_{i < k} (1 - q^(i+1)) = (q;q)_k`; `F q` is the sum over `k ≥ 1`,
written with the index `k + 1` for `k : ℕ`; the limit is taken along the filter of left
neighbourhoods `𝓝[<] 1` of `1` in `ℝ`, which only involves values `q < 1` close to `1` (so
`0 < q < 1` and the series converges). The word explicit cannot be formalized; the statement
exhibits one concrete closed-form `f`, which is what the question asks for. Nothing else in
the question is left out.
-/

namespace OMA.S_mo_388650

open Filter Topology Real

/-- The q-Pochhammer symbol `(q;q)_k = ∏_{i=1}^{k} (1 - q^i)`. -/
noncomputable def qPoch (q : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (1 - q ^ (i + 1))

/-- The series `F(q) = ∑_{k ≥ 1} q^(k^2) / (q;q)_k^2`. -/
noncomputable def F (q : ℝ) : ℝ :=
  ∑' k : ℕ, q ^ ((k + 1) ^ 2) / (qPoch q (k + 1)) ^ 2

/-- The proposed leading order `f(ε) = sqrt(ε / (2π)) * exp(π^2 / (6ε) - π^2 / 12)`. -/
noncomputable def f (ε : ℝ) : ℝ :=
  Real.sqrt (ε / (2 * π)) * Real.exp (π ^ 2 / (6 * ε) - π ^ 2 / 12)

theorem main : Tendsto (fun q : ℝ => F q / f (1 - q)) (𝓝[<] 1) (𝓝 1) := by
  sorry

end OMA.S_mo_388650
