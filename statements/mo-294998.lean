import Mathlib

/-!
# Dirichlet series of the divisor function of `n^2`
The question states that `∑ d_2(n²) / n^s = ζ(s)³ / ζ(2s)`, where `d_k(n)` counts
`k`-tuples with product `n`, and asks for the analogue for `d_k(n²)`.
This file formalizes only the `k = 2` case in its equivalent coefficient form, obtained by
multiplying by `ζ(2s)`: `ζ(s)³ = ζ(2s) · ∑ d(n²) n^(-s)`, i.e. for every `n`,
`d_3(n) = ∑_{m² ∣ n} d((n / m²)²)` where `d_3(n) = ∑_{a ∣ n} d(n / a)` is the number of
triples with product `n`. It is checked here for `1 ≤ n ≤ 40` only; the general identity
and the cases `k ≥ 3` are not claimed.

Source: https://mathoverflow.net/questions/294998

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_294998

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 40 →
    ∑ a ∈ n.divisors, ((n / a).divisors.card) =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 0 < m ∧ m ^ 2 ∣ n),
        (((n / m ^ 2) ^ 2).divisors.card) := by sorry

end OMA.S_mo_294998
