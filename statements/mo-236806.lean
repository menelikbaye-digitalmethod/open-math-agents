import Mathlib

/-!
# A q-Pochhammer form of a finite product (MathOverflow 236806)

The question concerns the `k`-th derivative in `z` of `∏_{t=1}^N 1/(2 - z^t)`. It states that this
product is the function `1 / (2^{1+N} (1/2; z)_{1+N})`, where `(a; q)_n = ∏_{j=0}^{n-1} (1 - a q^j)`
is the q-Pochhammer symbol, and that therefore the `k`-th derivative equals the `k`-th derivative of
that expression.

Formalized here: for every `N` the two functions of `z` agree (as functions on `ℂ`, with the
q-Pochhammer symbol written out as an explicit finite product), and consequently their `k`-th
iterated derivatives on `ℝ` agree for every `k`. The closed form for the derivatives, and the
large-`N` approximation asked about, are NOT formalized.

Source: https://mathoverflow.net/questions/236806

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_236806

theorem main : ∀ N : ℕ,
    (∀ z : ℂ, ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) =
      1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : ℂ) * z ^ j))) ∧
    (∀ k : ℕ, iteratedDeriv k (fun z : ℝ => ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))) =
      iteratedDeriv k (fun z : ℝ =>
        1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : ℝ) * z ^ j)))) := by sorry

end OMA.S_mo_236806
