import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Convergence of a certain sum

Source: https://mathoverflow.net/questions/324095 (James Baxter, 25 February 2019)
Credit: @yhay81

Let `g_i : [0, 1] → ℝ` (`i ∈ ℕ`) be `C^1` functions, and let `c > 0` be such that for every
`0 < ε < c` the partial sums `s(ε)_i = ∑_{k=0}^i ε^k g_k` converge uniformly on `[0, 1]` to a
`C^1` function `s(ε)`. Part i) of the question asks whether `s(ε) → s(0)` uniformly on `[0, 1]`
as `ε → 0`. Here `s(0)` is the value of the series at `ε = 0`, namely `g_0` (every term with
`k ≥ 1` vanishes). The functions are given as maps `ℝ → ℝ` and all conditions are imposed on
`[0, 1]` only; `ε → 0` is the limit from the right, since `s(ε)` is only defined for `ε > 0`.

Not stated here: part ii) of the question (uniform convergence of the derivatives
`s(ε)' → s(0)'`).
-/

namespace OMA.S_mo_324095

open Filter Set

theorem main :
    ∀ (g : ℕ → ℝ → ℝ) (c : ℝ) (s : ℝ → ℝ → ℝ),
      (∀ k, ContDiffOn ℝ 1 (g k) (Icc 0 1)) → 0 < c →
      (∀ ε ∈ Ioo 0 c,
        TendstoUniformlyOn (fun (i : ℕ) (x : ℝ) => ∑ k ∈ Finset.range (i + 1), ε ^ k * g k x)
          (s ε) atTop (Icc 0 1) ∧ ContDiffOn ℝ 1 (s ε) (Icc 0 1)) →
      TendstoUniformlyOn s (g 0) (nhdsWithin 0 (Ioi 0)) (Icc 0 1) := by
  sorry

end OMA.S_mo_324095
