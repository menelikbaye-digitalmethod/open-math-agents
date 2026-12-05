import Mathlib

/-!
# Distribution of harmonic sums mod 1

Source: https://mathoverflow.net/questions/436034

The question: consider the harmonic sums H_n = 1 + 1/2 + ... + 1/n, n = 1, 2, ..., and their
reductions mod 1, h_n = H_n - ⌊H_n⌋ ∈ [0, 1). Is the sequence (h_n)_{n ≥ 1} equidistributed?

The answer given here is no. `main` is the claim exactly as asked, and the proof file refutes it.

Reading. `harmonic n` is Mathlib's H_n and `Int.fract` is the reduction mod 1. A sequence in
[0, 1) is equidistributed when, for every interval [a, b) with 0 ≤ a < b ≤ 1, the proportion of the
indices 1 ≤ k ≤ n with h_k in [a, b) tends to b - a as n tends to infinity; this is the standard
definition.

Asks left out: whether the measures (1/n) ∑_{k ≤ n} δ_{h_k} converge weakly to some probability
measure on [0, 1], and what the limit is.

There was no posted answer on 2026-11-29 UTC.
The comments were read on 2026-11-29.
The answer and slow-growth argument follow Noam D. Elkies's comment of 2022-12-06.
The precise block estimates, contradiction, and Lean formalization are this submission's own.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_436034

theorem main :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      Filter.Tendsto
        (fun n : ℕ => (((Finset.Icc 1 n).filter
          (fun k => a ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < b)).card : ℝ) / n)
        Filter.atTop (nhds (b - a)) := by
  sorry

end OMA.S_mo_436034
