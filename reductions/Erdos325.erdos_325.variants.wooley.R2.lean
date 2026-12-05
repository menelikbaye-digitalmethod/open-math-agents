import FormalConjectures.ErdosProblems.«325»

/-!
# Erdős Problem 325 (Wooley's exponent): an integer core for `x^{0.91709477} ≪ N₃(x)`

The target is a real `IsBigO` bound with the real exponent `0.91709477`. `H2` is the integer
core: natural `C ≥ 1` and `N₀` with `x^{91709477} ≤ C · N₃(x)^{100000000}` for all `x ≥ N₀`,
where `N₃(x)` counts sums of three cubes below `x`. `H1` is the bridge:
`0.91709477 = 91709477/10⁸`, so real `10⁸`-th roots give `x^{0.91709477} ≤ C^{10⁻⁸} N₃(x)
≤ C · N₃(x)` eventually.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos325_erdos_325_variants_wooley_R2

open Asymptotics Filter

/-- Bridge: an eventual integer power bound gives the real-exponent `IsBigO`. -/
def H1 : Prop :=
  (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ x ≥ N₀,
      x ^ 91709477 ≤ C * Erdos325.cardIsSumThreePowerBelow 3 x ^ 100000000) →
    (fun x : ℕ => (x : ℝ) ^ (0.91709477 : ℝ)) =O[atTop]
      (fun x => (Erdos325.cardIsSumThreePowerBelow 3 x : ℝ))

/-- Integer core: `x^{91709477} ≤ C · N₃(x)^{10⁸}` eventually. -/
def H2 : Prop :=
  ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ x ≥ N₀,
    x ^ 91709477 ≤ C * Erdos325.cardIsSumThreePowerBelow 3 x ^ 100000000

theorem main : H1 → H2 → type_of% @Erdos325.erdos_325.variants.wooley := fun h1 h2 => h1 h2

end OMA.R_Erdos325_erdos_325_variants_wooley_R2
