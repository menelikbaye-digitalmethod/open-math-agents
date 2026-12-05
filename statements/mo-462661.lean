import Mathlib

open scoped BigOperators

namespace OMA.S_mo_462661

/-- The partial sum from the question, `S(n) = ∑_{k=1}^{⌊α(n)⌋} μ(k) G(n/k)`,
where `μ` is the Möbius function. -/
noncomputable def S (α : ℕ → ℝ) (G : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊α n⌋₊,
    ((ArithmeticFunction.moebius k : ℤ) : ℝ) * G ((n : ℝ) / (k : ℝ))

/-- The asymptotic claimed in the question's conclusion:
`S(n) ∼ 2 √n · log √n / log log √n`. -/
noncomputable def claimedAsymptotic (n : ℕ) : ℝ :=
  2 * Real.sqrt n * Real.log (Real.sqrt n) / Real.log (Real.log (Real.sqrt n))

/-- The set up is not correct: the given facts about `α` and `G` do not imply the claimed
asymptotic. For every `α(n) = C_n √n` with `1 < C_n < 2` (for all large `n`) and `C_n → 1`,
there is a function `G(x) = D_x · x / log x` with `1 < D_x < 2` for every `x > 1` and
`D_x → 1`, for which `S(n)` is NOT asymptotic to `2 √n log √n / log log √n`.
(The question's third given fact, that `∑_{k ≤ n} log(n/k) / log log(n/k)` is comparable to
`n / log n`, is a claimed lemma rather than data of the problem; it is false, so it is not
imposed as a hypothesis on `G`.) -/
theorem main :
    ∀ α : ℕ → ℝ,
      (∀ᶠ n : ℕ in Filter.atTop, Real.sqrt n < α n ∧ α n < 2 * Real.sqrt n) →
      Filter.Tendsto (fun n : ℕ => α n / Real.sqrt n) Filter.atTop (nhds 1) →
      ∃ G : ℝ → ℝ,
        (∀ x : ℝ, 1 < x → 1 < G x * Real.log x / x ∧ G x * Real.log x / x < 2) ∧
        Filter.Tendsto (fun x : ℝ => G x * Real.log x / x) Filter.atTop (nhds 1) ∧
        ¬ Asymptotics.IsEquivalent Filter.atTop (S α G) claimedAsymptotic := by
  sorry

end OMA.S_mo_462661
