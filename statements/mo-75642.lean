import Mathlib

/-!
# Distribution of `log_μ n` mod 1

Source: https://mathoverflow.net/questions/75642
Credit: @CydeWeys

For `0 < μ < 1`, let `⟨x⟩` denote the fractional part of `x` and consider the sequence
`⟨log_μ n⟩` for `n ≥ 1`. The question notes that `⟨log_μ n⟩` is dense in `[0, 1]` yet fails
to be uniformly distributed, and asks what is known about its distribution.

Answer stated: for every `0 < μ < 1`:
1. The sequence `n ↦ Int.fract (Real.log n / Real.log μ)` (`n ≥ 1`) is dense in `[0, 1)`.
2. For every `α ∈ (0, 1)`, the empirical distribution function
   `F_N(α) = #{1 ≤ n ≤ N | Int.fract (log_μ n) < α} / N` has exact oscillation limits
   `liminf_{N → ∞} F_N(α) = (μ^(-α) - 1) / (μ^(-1) - 1)` and
   `limsup_{N → ∞} F_N(α) = (1 - μ^α) / (1 - μ)`.
3. In particular, `F_N(α)` does not converge to `α` (since `liminf < α < limsup`), so the
   sequence is not uniformly distributed modulo 1.
4. Weighted logarithmically (generalized Benford law), the sequence is uniformly distributed:
   `((∑ n ∈ {1 ≤ n ≤ N | Int.fract (log_μ n) < α}, 1 / n) / log N) → α` as `N → ∞`.
-/

namespace OMA.S_mo_75642

/-- Fractional part of `log_μ n = Real.log n / Real.log μ`. -/
noncomputable def fracLog (μ : ℝ) (n : ℕ) : ℝ :=
  Int.fract (Real.log (n : ℝ) / Real.log μ)

/-- Empirical cumulative distribution function at `α` over `{1, ..., N}`. -/
noncomputable def empCDF (μ α : ℝ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter fun n => fracLog μ n < α).card : ℝ) / (N : ℝ)

/-- Logarithmically weighted empirical cumulative distribution function at `α` over `{1, ..., N}`. -/
noncomputable def logCDF (μ α : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ (Finset.Icc 1 N).filter fun n => fracLog μ n < α, (n : ℝ)⁻¹) / Real.log (N : ℝ)

theorem main :
    ∀ μ : ℝ, 0 < μ → μ < 1 →
      (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
        ∃ n : ℕ, 1 ≤ n ∧ u < fracLog μ n ∧ fracLog μ n < v) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        Filter.liminf (fun N : ℕ => empCDF μ α N) Filter.atTop =
          (μ ^ (-α) - 1) / (μ ^ (-1 : ℝ) - 1) ∧
        Filter.limsup (fun N : ℕ => empCDF μ α N) Filter.atTop =
          (1 - μ ^ α) / (1 - μ) ∧
        (¬ Filter.Tendsto (fun N : ℕ => empCDF μ α N) Filter.atTop (nhds α)) ∧
        Filter.Tendsto (fun N : ℕ => logCDF μ α N) Filter.atTop (nhds α)) := by
  sorry

end OMA.S_mo_75642
