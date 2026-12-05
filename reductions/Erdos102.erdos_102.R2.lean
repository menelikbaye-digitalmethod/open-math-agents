import FormalConjectures.ErdosProblems.«102»

/-!
# Erdős 102: a core at the densities `c = 1/(k+1)`

The target asks that `h_c(n) → ∞` for every `c > 0`. `H2` is the core along the densities `c = 1/(k+1)`: for
every `k` and `M`, eventually `M ≤ h_{1/(k+1)}(n)`. `H1` is the bridge: `h_c(n)` is monotone in `c` (a configuration
admissible for `c` is admissible for any smaller density), and every `c > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos102_erdos_102_R2

open Filter Asymptotics

/-- Bridge: monotonicity of `h_c` in `c` transfers the `1/(k+1)` core to every `c > 0`. -/
def H1 : Prop :=
  (∀ k M : ℕ, ∀ᶠ n in Filter.atTop, (M : ℕ∞) ≤ Erdos102.h (1 / ((k : ℝ) + 1)) n) →
    ∀ c > 0, ∀ M : ℕ, ∀ᶠ n in Filter.atTop, (M : ℕ∞) ≤ Erdos102.h c n

/-- Core: for all `k, M`, eventually `M ≤ h_{1/(k+1)}(n)`. -/
def H2 : Prop :=
  ∀ k M : ℕ, ∀ᶠ n in Filter.atTop, (M : ℕ∞) ≤ Erdos102.h (1 / ((k : ℝ) + 1)) n

theorem main : H1 → H2 → type_of% @Erdos102.erdos_102 := fun h1 h2 => h1 h2

end OMA.R_Erdos102_erdos_102_R2
