import FormalConjectures.ErdosProblems.«241»

/-!
# Erdős Problem 241: an integer core for `f(N) ~ N^(1/3)`

The target is a real asymptotic equivalence with the real power `N^(1/3)`. `H2` is the integer core:
for every `k`, eventually `k^3 N ≤ (k+1)^3 f(N)^3 ≤ (k+2)^3 N`, i.e. `f(N)` lies between
`(k/(k+1)) N^(1/3)` and `((k+2)/(k+1)) N^(1/3)`, stated with cubes so that only natural numbers occur.
`H1` is the bridge: `(N^(1/3))^3 = N`, cube roots are monotone on `[0, ∞)`, so
`|f(N) - N^(1/3)| ≤ N^(1/3)/(k+1)`, and choosing `k + 1 > 1/c` gives the little-o bound.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos241_erdos_241_R2

open Filter Finset
open scoped Asymptotics

/-- Bridge: the two-sided integer cube bounds for every `k` give `f(N) ~ N^(1/3)`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      k ^ 3 * N ≤ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ∧ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N) →
    (fun N ↦ (Erdos241.f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))

/-- Integer core: for every `k`, eventually `k^3 N ≤ (k+1)^3 f(N)^3 ≤ (k+2)^3 N`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    k ^ 3 * N ≤ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ∧ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N

theorem main : H1 → H2 → type_of% @Erdos241.erdos_241 := fun h1 h2 => h1 h2

end OMA.R_Erdos241_erdos_241_R2
