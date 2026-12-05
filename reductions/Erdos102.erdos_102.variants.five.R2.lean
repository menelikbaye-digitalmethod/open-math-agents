import FormalConjectures.ErdosProblems.«102»

/-!
# Erdős 102 (five): a core at the densities `c = 1/(k+1)`

The target asks that `5 ≤ h_c(n)` eventually for every `c > 0`. `H2` is the core along the densities `c = 1/(k+1)`.
`H1` is the bridge: `h_c(n)` is monotone in `c` (a configuration admissible for `c` is admissible for any smaller
density), and every `c > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos102_erdos_102_variants_five_R2

open Filter Asymptotics

/-- Bridge: monotonicity of `h_c` in `c` transfers the `1/(k+1)` core to every `c > 0`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∀ᶠ n in Filter.atTop, (5 : ℕ∞) ≤ Erdos102.h (1 / ((k : ℝ) + 1)) n) →
    ∀ c > 0, ∀ᶠ n in Filter.atTop, (5 : ℕ∞) ≤ Erdos102.h c n

/-- Core: for every `k`, eventually `5 ≤ h_{1/(k+1)}(n)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ n in Filter.atTop, (5 : ℕ∞) ≤ Erdos102.h (1 / ((k : ℝ) + 1)) n

theorem main : H1 → H2 → type_of% @Erdos102.erdos_102.variants.five := fun h1 h2 => h1 h2

end OMA.R_Erdos102_erdos_102_variants_five_R2
