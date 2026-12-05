import FormalConjectures.ErdosProblems.«544»

/-!
# Erdős Problem 544 (ii): an integer core for `R(3,k+1) - R(3,k) = o(k)`

`H2` is the integer core: for every natural `M`, for all large `k`,
`M · |R(3,k+1) - R(3,k)| ≤ k` (in `ℤ`). `H1` is the bridge: for `c > 0` pick `M` with `1/M < c`,
so `|R(3,k+1) - R(3,k)| ≤ k/M ≤ c k` eventually, which is `isLittleO_iff`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos544_erdos_544_parts_ii_R2

open Filter

/-- Bridge: the integer bound for every `M` gives the `o(k)` statement. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      (M : ℤ) * |(SimpleGraph.classicalRamsey 3 (k + 1) : ℤ) - (SimpleGraph.classicalRamsey 3 k : ℤ)| ≤ k) →
    (fun k : ℕ ↦ (SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
      (SimpleGraph.classicalRamsey 3 k : ℝ)) =o[atTop] (fun k : ℕ ↦ (k : ℝ))

/-- Integer core: for every `M`, eventually `M |R(3,k+1) - R(3,k)| ≤ k`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ k ≥ N,
    (M : ℤ) * |(SimpleGraph.classicalRamsey 3 (k + 1) : ℤ) - (SimpleGraph.classicalRamsey 3 k : ℤ)| ≤ k

theorem main : H1 → H2 → type_of% @Erdos544.erdos_544.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos544_erdos_544_parts_ii_R2
