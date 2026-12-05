import FormalConjectures.ErdosProblems.«1201»

/-!
# Erdős Problem 1201: an integer core over the densities `1 - 1/j`

The target is an extended-real `liminf` of the real density `count(x) / x`, bounded below by
`1 - η` for every `η > 0`. `H2` is the integer core: for every `ε > 0` and `j ≥ 1` some `k` and
`N₀` give `(j - 1) x ≤ j · count(x)` for all `x ≥ N₀`. `H1` is the bridge: for `η > 0` pick a real
`0 < t < η` and `j` with `1/j < t`; then eventually `count(x)/x ≥ 1 - 1/j`, so the liminf is at
least `1 - 1/j ≥ 1 - η`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1201_erdos_1201_R3

open Nat Filter Finset

open scoped Classical in
/-- Bridge: eventual integer density bounds for every `j` give the extended-real liminf bound. -/
def H1 : Prop :=
  (∀ ε > (0 : ℝ), ∀ j : ℕ, 0 < j → ∃ k N₀ : ℕ, ∀ x : ℕ, N₀ ≤ x →
      (j - 1) * x ≤ j * count (· ∈ Erdos1201.Erdos1201Set ε k) x) →
    ∀ ε > 0, ∀ η > 0, ∃ k : ℕ,
      atTop.liminf (fun x : ℕ ↦
        (((count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal)) ≥ (1 - η : EReal)

open scoped Classical in
/-- Integer core: for every `ε > 0` and `j ≥ 1`, eventually `(j - 1) x ≤ j · count(x)` for some `k`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ j : ℕ, 0 < j → ∃ k N₀ : ℕ, ∀ x : ℕ, N₀ ≤ x →
    (j - 1) * x ≤ j * count (· ∈ Erdos1201.Erdos1201Set ε k) x

theorem main : H1 → H2 → type_of% @Erdos1201.erdos_1201 := fun h1 h2 => h1 h2

end OMA.R_Erdos1201_erdos_1201_R3
