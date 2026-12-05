import FormalConjectures.ErdosProblems.«979»

/-!
# Erdős Problem 979: a finite-witness core for `limsup f_k(n) = ∞`

The target asks, for each `k ≥ 2`, that the `ℕ∞`-valued `limsup` of the solution counts
`f_k(n) = #{p_1^k + ⋯ + p_k^k = n}` is `⊤`. `H2` is the finitary core: for every `M` and `N` there is
`n ≥ N` with `M` distinct explicit solutions (a finset of prime multisets). `H1` is the bridge: those
witnesses give `M ≤ f_k(n)` frequently, hence `M ≤ limsup f_k` for every natural `M`, so it is `⊤`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos979_erdos_979_R2

open Filter Asymptotics

/-- Bridge: `M` explicit solutions at arbitrarily large `n`, for every `M`, give `limsup f_k(n) = ⊤`. -/
def H1 : Prop :=
  (∀ k ≥ 2, ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧
      ∀ P ∈ S, P ∈ Erdos979.solutionSet n k) →
    ∀ k ≥ 2, Filter.limsup (fun n => (Erdos979.solutionSet n k).encard) Filter.atTop = ⊤

/-- Finitary core: for every `M` and `N`, some `n ≥ N` has a finset of `M` solutions. -/
def H2 : Prop :=
  ∀ k ≥ 2, ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧
      ∀ P ∈ S, P ∈ Erdos979.solutionSet n k

theorem main : H1 → H2 → type_of% @Erdos979.erdos_979 := fun h1 h2 => h1 h2

end OMA.R_Erdos979_erdos_979_R2
