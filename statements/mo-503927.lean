import Mathlib

/-!
# MathOverflow 503927: Convergence from some recursive hierarchy inequality (II)

Source: https://mathoverflow.net/questions/503927
Credit: @YevhenDiachenko0

The question: let `f^N_n : [0,T] → [0,2]` be continuous functions with `f^N_n(0) = 0` such that
for all `n = 1, ..., N-1` and all `t ∈ [0,T]`
`f^N_n(t) ≤ C n ∫_0^t (f^N_{n+1}(u) + f^N_n(u)) du + C n^2 / sqrt(N - n) * t`,
where `C > 0` is a constant. Is it true that `f^N_n(t) → 0` as `N → ∞` for every fixed `n`, `t`?

Conventions: `f N n` stands for `f^N_n` and is a function `ℝ → ℝ` of which only the values on
`[0,T]` are constrained (continuity on `[0,T]`, values in `[0,2]`, value `0` at `0`); these
hypotheses are imposed exactly for the indices `1 ≤ n ≤ N`, and the inequality for
`1 ≤ n ≤ N - 1`. The integral is the interval integral `∫ u in 0..t`. The constants `C > 0`
and `T` do not depend on `N`, `n`. The conclusion is for every `n ≥ 1` and every `t ∈ [0,T]`
(the sequence `N ↦ f N n t` is only constrained for `N ≥ n`, which is all that matters for the
limit).
-/

namespace OMA.S_mo_503927

/-- For every fixed `n ≥ 1` and `t ∈ [0,T]`, `f^N_n(t) → 0` as `N → ∞`. -/
theorem main :
    ∀ (C T : ℝ) (f : ℕ → ℕ → ℝ → ℝ), 0 < C →
      (∀ N n : ℕ, 1 ≤ n → n ≤ N → ContinuousOn (f N n) (Set.Icc 0 T)) →
      (∀ N n : ℕ, 1 ≤ n → n ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, f N n t ∈ Set.Icc (0 : ℝ) 2) →
      (∀ N n : ℕ, 1 ≤ n → n ≤ N → f N n 0 = 0) →
      (∀ N n : ℕ, 1 ≤ n → n < N → ∀ t ∈ Set.Icc (0 : ℝ) T,
        f N n t ≤ C * n * (∫ u in (0 : ℝ)..t, (f N (n + 1) u + f N n u))
          + C * (n : ℝ) ^ 2 / Real.sqrt ((N : ℝ) - n) * t) →
      ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) T,
        Filter.Tendsto (fun N : ℕ => f N n t) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_503927
