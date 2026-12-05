import Mathlib

/-!
# Expected value of a cyclic sum of products of independent Bernoulli variables

The question considers independent binary random variables `X_1, ..., X_n, Y_1, ..., Y_n`, each
equal to 1 with probability `1/k`, and the cyclic sum
`Z = X_1 (Y_1 + ... + Y_k) + X_2 (Y_2 + ... + Y_{k+1}) + ... + X_n (Y_n + Y_1 + ... + Y_{k-1})`,
and states that it is easy to see that `E[Z] = n/k`. This file formalizes exactly that stated
expectation (not the question's actual ask, which is a tail bound for `Z`): indices are taken in
`ZMod n` so that `Y` indices wrap around, `1 <= k <= n`, the variables are `{0,1}`-valued, measurable,
jointly independent (all `2n` of them), and `P(X_i = 1) = P(Y_i = 1) = 1/k`; then `E[Z] = n/k`.

Source: https://mathoverflow.net/questions/285932
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_285932

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (n k : ℕ) [NeZero n], 0 < k → k ≤ n →
    ∀ (X Y : ZMod n → Ω → ℝ),
    (∀ i, Measurable (X i)) → (∀ i, Measurable (Y i)) →
    (∀ i ω, X i ω = 0 ∨ X i ω = 1) → (∀ i ω, Y i ω = 0 ∨ Y i ω = 1) →
    (∀ i, P (X i ⁻¹' {1}) = ENNReal.ofReal (1 / k)) →
    (∀ i, P (Y i ⁻¹' {1}) = ENNReal.ofReal (1 / k)) →
    ProbabilityTheory.iIndepFun (fun a : ZMod n ⊕ ZMod n => Sum.elim X Y a) P →
    ∫ ω, (∑ i : ZMod n, X i ω * ∑ j ∈ Finset.range k, Y (i + (j : ZMod n)) ω) ∂P
      = (n : ℝ) / k := by sorry

end OMA.S_mo_285932
