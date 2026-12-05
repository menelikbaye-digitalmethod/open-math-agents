import FormalConjectures.ErdosProblems.«657»

/-!
# Erdős Problem 657 in `ℝ^k`: a quantifier core without the growth function

The target asks, for each dimension `k ≥ 1`, for a function `f → ∞` with `f(n) n ≤ D(A)` for every
isosceles-free `n`-point set `A ⊆ ℝ^k`, where `D(A)` is the number of distinct distances. `H2` is
the integer core with no function: for every natural `M`, all large `n` and all such `A` satisfy
`M n ≤ D(A)`. `H1` is the bridge, a diagonal construction: with `N(M)` the thresholds of the core,
`f(n)` is the largest `M ≤ n` with `N(M') ≤ n` for all `M' ≤ M` (`Nat.findGreatest`); it tends to
infinity and satisfies the bound at every `n`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos657_erdos_657_variants_higher_dim_R2

open Filter
open scoped EuclideanGeometry

/-- Bridge: uniform linear lower bounds for every `M` give a growth function `f → ∞`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset (ℝ^k), A.card = n →
      (A : Set (ℝ^k)).IsIsoscelesFree → M * n ≤ distinctDistances A) →
    ∀ k : ℕ, 1 ≤ k → ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      ∀ n : ℕ, ∀ A : Finset (ℝ^k), A.card = n → (A : Set (ℝ^k)).IsIsoscelesFree →
        f n * (n : ℝ) ≤ (distinctDistances A : ℝ)

/-- Integer core: for each `M`, large isosceles-free sets in `ℝ^k` have at least `M n` distances. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset (ℝ^k), A.card = n →
    (A : Set (ℝ^k)).IsIsoscelesFree → M * n ≤ distinctDistances A

theorem main : H1 → H2 → type_of% @Erdos657.erdos_657.variants.higher_dim :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos657_erdos_657_variants_higher_dim_R2
