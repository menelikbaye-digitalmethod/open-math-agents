import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Sequences of bounded variation and series convergence

Source: https://mathoverflow.net/questions/400921 (Bo Peng, 3 August 2021).
-/

namespace OMA.S_mo_400921

/-- `A x` is the set of real sequences `a` such that the partial sums of `x n * a n` converge. -/
def A (x : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {a : ℕ → ℝ | ∃ L : ℝ,
    Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, x n * a n) Filter.atTop (nhds L)}

theorem main :
    ∀ (k : ℕ) (xs : Fin k → ℕ → ℝ) (y : ℕ → ℝ),
      (⋂ m : Fin k, A (xs m)) ⊆ A y ↔
        ∃ (N₀ : ℕ) (L : Fin k → ℕ → ℝ),
          (∀ m : Fin k, Summable (fun n : ℕ => |L m (n + 1) - L m n|)) ∧
            ∀ n : ℕ, N₀ ≤ n → y n = ∑ m : Fin k, xs m n * L m n := by
  sorry

end OMA.S_mo_400921
