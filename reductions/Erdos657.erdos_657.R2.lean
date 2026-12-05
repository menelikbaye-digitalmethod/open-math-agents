import FormalConjectures.ErdosProblems.«657»

/-!
# Erdős Problem 657: an integer core for `f(n) → ∞`

The target asks for `f → ∞` with `f(n) n ≤ D(A)` for every isosceles-free `n`-point set `A`, where `D(A)`
is the number of distinct distances. `H2` is the integer core: for every `K` there is `N` with `K n ≤ D(A)` for
all isosceles-free `A` with `|A| = n ≥ N`. `H1` is the bridge: choosing `N(K)`, the function
`f(n) = max {K ≤ n : N(K) ≤ n}` tends to infinity and satisfies the bound at every `n`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos657_erdos_657_R2

open Filter Asymptotics EuclideanGeometry

/-- Bridge: thresholds `N(K)` for the integer bounds `K n ≤ D(A)` give a function `f → ∞` with `f(n) n ≤ D(A)`. -/
def H1 : Prop :=
  (∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², A.card = n →
      (A : Set ℝ²).IsIsoscelesFree → K * n ≤ distinctDistances A) →
    ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      ∀ n : ℕ, ∀ A : Finset ℝ², A.card = n → (A : Set ℝ²).IsIsoscelesFree →
        f n * (n : ℝ) ≤ (distinctDistances A : ℝ)

/-- Integer core: for every `K` there is `N` with `K n ≤ D(A)` for every isosceles-free `A` with `|A| = n ≥ N`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², A.card = n →
      (A : Set ℝ²).IsIsoscelesFree → K * n ≤ distinctDistances A

theorem main : H1 → H2 → type_of% @Erdos657.erdos_657 := fun h1 h2 => h1 h2

end OMA.R_Erdos657_erdos_657_R2
