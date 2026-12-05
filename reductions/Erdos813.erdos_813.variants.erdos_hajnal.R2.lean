import FormalConjectures.ErdosProblems.«813»

/-!
# Erdős Problem 813 (Erdős–Hajnal bounds): an integer core for `n^{1/3} ≪ h(n) ≪ n^{1/2}`

The target is a pair of `IsBigO` statements with real powers `1/3` and `1/2`. `H2` is the
integer core: a natural `C ≥ 1` and threshold `N₀` with `n ≤ C · h(n)^3` and `h(n)^2 ≤ C · n`
for all `n ≥ N₀`. `H1` is the bridge: real cube and square roots are monotone, so
`n^{1/3} ≤ C^{1/3} h(n) ≤ C h(n)` and `h(n) ≤ C^{1/2} n^{1/2} ≤ C n^{1/2}` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2

open Filter Asymptotics

/-- Bridge: eventual integer bounds `n ≤ C h³`, `h² ≤ C n` give both `IsBigO` estimates. -/
def H1 : Prop :=
  (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀, n ≤ C * Erdos813.h n ^ 3 ∧ Erdos813.h n ^ 2 ≤ C * n) →
    (fun n : ℕ ↦ (n : ℝ) ^ (1 / 3 : ℝ)) =O[atTop] (fun n ↦ (Erdos813.h n : ℝ)) ∧
      (fun n : ℕ ↦ (Erdos813.h n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ))

/-- Integer core: `h(n)^3 ≫ n` and `h(n)^2 ≪ n` with one natural constant. -/
def H2 : Prop :=
  ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀, n ≤ C * Erdos813.h n ^ 3 ∧ Erdos813.h n ^ 2 ≤ C * n

theorem main : H1 → H2 → type_of% @Erdos813.erdos_813.variants.erdos_hajnal :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R2
