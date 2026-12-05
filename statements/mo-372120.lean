import Mathlib

/-!
# Failure of property (K) for C[0,1]
Block coefficients may vanish to omit indices, and Mackey convergence is uniform convergence
on weakly compact subsets.
Source: https://mathoverflow.net/questions/372120
-/

namespace OMA.S_mo_372120

open Filter Set
open scoped Topology

abbrev Interval := Icc (0 : ℝ) 1
abbrev CInterval := C(Interval, ℝ)
abbrev Dual := CInterval →L[ℝ] ℝ

def PropertyK : Prop :=
  ∀ u : ℕ → Dual, ∀ u₀ : Dual,
    (∀ f : CInterval, Tendsto (fun n ↦ u n f) atTop (𝓝 (u₀ f))) →
    ∃ (cut : ℕ → ℕ) (weight : ℕ → ℕ → ℝ) (v : Dual),
      StrictMono cut ∧
      (∀ n, ∀ j ∈ Finset.Ico (cut n) (cut (n + 1)), 0 ≤ weight n j) ∧
      (∀ n, ∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j = 1) ∧
      ∀ K : Set CInterval, IsCompact (toWeakSpace ℝ CInterval '' K) →
        ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ f ∈ K,
          |(∑ j ∈ Finset.Ico (cut n) (cut (n + 1)), weight n j * u j f) - v f| < ε

theorem main : ¬ PropertyK := by sorry

end OMA.S_mo_372120
