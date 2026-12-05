import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Covering/Bracketing number of monotone functions on $\mathbb{R}$ with uniformly bounded derivatives

Source: https://mathoverflow.net/questions/424956
Credit: @yhay81

Let `𝓕` be the set of all distribution functions on `ℝ`. Before asking its question, the source
states that the `L_r(Q)` bracketing bound fails for the sup norm: "In fact,
`N_{[]}(ε, 𝓕, ‖·‖_∞) = ∞` for `ε < 1/2`." That claim is stated here.

A distribution function is a nondecreasing, right-continuous `F : ℝ → ℝ` with `F → 0` at `-∞`
and `F → 1` at `+∞`. An `ε`-bracket is a pair of functions `l ≤ u` (not required to be
distribution functions) with `sup_x |u x - l x| ≤ ε`, and it contains `F` when `l ≤ F ≤ u`
pointwise. `N_{[]}(ε, 𝓕, ‖·‖_∞) = ∞` means that no finite family of `ε`-brackets contains every
distribution function.

Not stated here: the question itself, about bracketing and covering numbers of distribution
functions with densities bounded in `C^m`.
-/

namespace OMA.S_mo_424956

open Filter Topology

/-- For `0 < ε < 1/2`, no finitely many `ε`-brackets in the sup norm cover all distribution
functions on `ℝ`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∀ (n : ℕ) (l u : Fin n → ℝ → ℝ), (∀ k x, |u k x - l k x| ≤ ε) →
        ¬ ∀ F : ℝ → ℝ, Monotone F → (∀ x, ContinuousWithinAt F (Set.Ici x) x) →
          Tendsto F atBot (𝓝 0) → Tendsto F atTop (𝓝 1) →
            ∃ k, ∀ x, l k x ≤ F x ∧ F x ≤ u k x := by
  sorry

end OMA.S_mo_424956
